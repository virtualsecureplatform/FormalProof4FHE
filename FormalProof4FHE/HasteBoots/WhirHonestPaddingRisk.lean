module
public import FormalProof4FHE.HasteBoots.WhirHonestPaddingCandidates

@[expose] public section
/-! One exceptional set covers all generated lookup branches whose
unsafe padded entries lie in the fixed candidate pool. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestPaddingRisk
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirLookupRegistration (Setup Draws)
open WhirLookupRetry (challenges)
open WhirLookupLayout (rows)
open WhirHonestRetryPosition (recorded)
open WhirHonestRetryRisk (loss risk)
open WhirHonestPaddingCandidates (Pool candidates covers test small)
open WhirHonestPadding (Avoids)
open WhirHonestPointers (Plan)
open WhirHonestLoop (Run)
open WhirForkExecution (Passed)
open WhirHonestLookupSampler (passed)
open WhirHonestBranchProducer (produce)
open WhirGkrLayout (Chain)
open WhirGkrTerminal (Data)
open WhirDeltaParent (Parent)
open WhirDeltaExecution (Built)
open WhirTerminalWire (Message)
open WhirHonestChainWriter (Flags)
open WhirOtp (Memory)
noncomputable section

variable {S A : Type} (step : S → OracleMachine.Command S A) (start : S)
    (pr : Digest) (q attempts : ℕ) (pool : Pool)

def bad := loss step start pr q (test pool) attempts

theorem bound : law (bad step start pr q attempts pool) ≤ risk q attempts pool.card :=
  WhirHonestRetryRisk.bound step start pr q (test pool) pool.card (small pool) attempts

variable {s : Setup} {r n m : ℕ} {w : World} (x : Plan s r)

theorem avoids (outside : w ∉ bad step start pr q attempts pool)
    (sub : candidates x ⊆ pool) {fuel : ℕ} {pre post : Input} {ds : Draws s}
    (ok : Passed w (history step q start w).2
      (challenges pr fuel attempts _ (rows s.keys) pre) (post,ds)) :
    Avoids x ds := by
  intro g hit
  exact outside ⟨(ds g).1,(ds g).2,recorded pr fuel ok g,covers x sub g _ _ hit⟩

theorem branch (outside : w ∉ bad step start pr q attempts pool)
    (sub : candidates x ⊆ pool)
    {fuel : ℕ} {p : Parent} {c chain : Chain s n m} {a : Memory} {f : Flags s}
    {data : Data s} {msg : Message data} {out : Built} {obs : List Observation}
    (run : Run w (produce pr fuel attempts p c a x f data msg) (chain,out) obs)
    (seen : obs.Sublist (history step q start w).2) :
    Avoids x chain.stage.draws := by
  obtain ⟨base,z,_,gen,_,rfl,_⟩ :=
    (WhirHonestBranchProducer.exact_run pr fuel attempts p c a x f data msg).mp run
  obtain ⟨_,_,_,l0,l1,l2,l3,_,draw,_,_,_,rfl⟩ :=
    WhirHonestDeltaSampler.recorded pr fuel attempts p c a x f _ gen
  have inc : l1.Sublist (history step q start w).2 :=
    (List.sublist_append_left l1 l2).trans ((List.sublist_append_right l0 _).trans
      ((List.sublist_append_left _ (l3 ++ [])).trans seen))
  exact avoids step start pr q attempts pool x outside sub
    ⟨(passed draw).1,(passed draw).2.trans inc⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestPaddingRisk
