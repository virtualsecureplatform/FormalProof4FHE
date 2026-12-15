module
public import FormalProof4FHE.HasteBoots.WhirHonestGuardedProducer

@[expose] public section
/-! The producer fills challenges but keeps both circuit positions
from its seed. No equality of the other chain fields is required. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestChainPosition
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirOtp (Memory)
open WhirHonestPointers (Plan)
open WhirHonestChainWriter (Flags)
open WhirDeltaParent (Parent)
open WhirDeltaExecution (Built)
open WhirHonestBranchProducer (produce)
open WhirHonestLoop (Run parts done)
open WhirHonestCommitPlan (Fields)
open WhirHonestPackageSampler (Recipe)
open WhirHonestGuardedProducer (checked)
open WhirHonestDenominatorPair (Pair)
open WhirStageReader (Spec)
noncomputable section

variable {s t : Setup} {n m r : ℕ} {w : World} {obs : List Observation}

structure Same (seed fresh : Chain s n m) : Prop where
  loc : fresh.stage.loc = seed.stage.loc
  mult : fresh.stage.mult = seed.stage.mult

variable (pr : Digest) (fuel attempts : ℕ)

theorem branch (p : Parent) (c : Chain s n m) (a : Memory) (x : Plan s r) (f : Flags s)
    (data : WhirGkrTerminal.Data s) (msg : WhirTerminalWire.Message data)
    {b : Chain s n m} {out : Built}
    (ok : Run w (produce pr fuel attempts p c a x f data msg) (b,out) obs) :
    Same c b := by
  obtain ⟨base,z,_,gen,_,rfl,_⟩ :=
    (WhirHonestBranchProducer.exact_run pr fuel attempts p c a x f data msg).mp ok
  unfold WhirHonestDeltaSampler.generate at gen
  obtain ⟨⟨_,mid⟩,_,_,prep,last,_⟩ := parts gen
  obtain ⟨_,_,_,_,ret,_⟩ := parts last
  obtain ⟨eq,_⟩ := done ret
  cases eq
  unfold WhirHonestLookupSampler.prepare at prep
  obtain ⟨_,_,_,_,rest,_⟩ := parts prep
  obtain ⟨ds,_,_,_,gkr,_⟩ := parts rest
  have h := WhirHonestGkrSampler.stage pr fuel (WhirHonestLookupSampler.start c ds.2) a x f gkr
  have loc := congrArg WhirTopCircuit.Stage.loc h.symm
  have mult := congrArg WhirTopCircuit.Stage.mult h.symm
  exact ⟨loc,mult⟩

variable {k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (a : Memory) (u : Recipe l z s t n m k) (h : Fields i k) (v : Fin 4 → Digest)

theorem pair (b : Chain s n m) (d : Chain t n m) {out : Pair s t n m}
    (ok : Run w (checked pr fuel attempts a u h v b d) out obs) :
    Same b out.1.1 ∧ Same d out.2.1 := by
  have run := ((WhirHonestGuardedProducer.exact_run pr fuel attempts a u h v b d out).mp ok).1
  obtain ⟨⟨_,_⟩,_,_,br,rest,_⟩ := parts run
  obtain ⟨⟨_,_⟩,_,_,ks,ret,_⟩ := parts rest
  obtain ⟨rfl,_⟩ := done ret
  exact ⟨branch pr fuel attempts _ _ _ _ _ _ _ br,branch pr fuel attempts _ _ _ _ _ _ _ ks⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestChainPosition
