module
public import FormalProof4FHE.HasteBoots.WhirHonestDenominators

@[expose] public section
/-! On a produced chain the table retry already excludes zeros on
active rows. The top test rejects exactly the remaining padding hits. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDenominatorPair
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirDeltaParent (Parent)
open WhirDeltaExecution (Built)
open WhirTerminalWire (Message)
open WhirHonestBranchProducer (produce)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags)
open WhirHonestDenominators (Good criterion)
open WhirHonestRetries (Accepted ValidPadding)
open WhirHonestPadding (Avoids)
open WhirHonestCommitPlan (Fields)
open WhirHonestPackageSampler (Recipe left right)
open WhirHonestProducerPair (generate output)
open WhirHonestLoop (Run)
open WhirOtp (Memory)
open WhirStageReader (Spec)
noncomputable section

variable {s t : Setup} {n m r : ℕ} (pr : Digest) (fuel attempts : ℕ)
    (p : Parent) (c : Chain s n m) (a : Memory) (x : Plan s r) (f : Flags s)
    (data : Data s) (msg : Message data)
    {w : World} {obs : List Observation}

theorem accepted {chain : Chain s n m} {out : Built}
    (run : Run w (produce pr fuel attempts p c a x f data msg) (chain,out) obs) :
    Accepted chain.stage.draws := by
  obtain ⟨base,z,_,gen,_,rfl,_⟩ :=
    (WhirHonestBranchProducer.exact_run pr fuel attempts p c a x f data msg).mp run
  obtain ⟨_,_,_,_,_,_,_,_,draw,_⟩ :=
    WhirHonestDeltaSampler.recorded pr fuel attempts p c a x f _ gen
  exact WhirHonestRetries.accepted _ pr fuel attempts (WhirHonestLookupSampler.passed draw)

variable {k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (u : Recipe l z s t n m k) (h : Fields i k) (v : Fin 4 → Digest)
    (b : Chain s n m) (d : Chain t n m) {lx ly : Built}

abbrev Pair (s t : Setup) (n m : ℕ) := (Chain s n m × Built) × (Chain t n m × Built)

def GoodPair (out : Pair s t n m) :=
  Good out.1.1 a (left u) u.flags.left ∧ Good out.2.1 a (right u) u.flags.right

def Safe :=
  Avoids (left u) u.base.job.layout.plan.left.stage.draws ∧
  Avoids (right u) u.base.job.layout.plan.right.stage.draws

theorem exact_pair (run : Run w (generate pr fuel attempts a u h v b d) (output u lx ly) obs) :
    GoodPair a u (output u lx ly) ↔ Safe u := by
  obtain ⟨_,_,br,ks,_⟩ := (WhirHonestProducerPair.split pr fuel attempts a u h v b d).mp run
  have leftOK := accepted _ _ _ _ _ _ _ _ _ _ br
  have rightOK := accepted _ _ _ _ _ _ _ _ _ _ ks
  exact and_congr (criterion _ _ _ _ leftOK) (criterion _ _ _ _ rightOK)

theorem automatic (bl : ValidPadding (left u)) (dr : ValidPadding (right u)) : Safe u :=
  ⟨WhirHonestPadding.automatic _ _ bl,WhirHonestPadding.automatic _ _ dr⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestDenominatorPair
