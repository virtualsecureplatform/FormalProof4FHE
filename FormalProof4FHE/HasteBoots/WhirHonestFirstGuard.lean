module
public import FormalProof4FHE.HasteBoots.WhirHonestFirstTry

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestFirstGuard
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirSharedMachine (history)
open WhirLookupRegistration (Setup Draws)
open WhirLookupRetry (challenges)
open WhirLookupLayout (rows)
open WhirHonestFirstTry (Clear Includes accepted)
open WhirHonestRetryPosition (Pair distance)
open WhirLookupRetry (Rows retry label)
open WhirForkExecution (split sampled returned)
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

variable {pr : Digest} {w : World} {log : List Observation} {pool : Pool}
    (zero : [] ∈ pool) (clear : Clear pool pr w log) {fuel attempts : ℕ}
include zero clear

theorem recorded {n len : ℕ} {rs : Fin n → Rows len} (inc : Includes pool rs)
    {pre : Input} {out : Input × WhirLookupRetry.Values n}
    (ok : Passed w log (challenges pr fuel attempts n rs pre) out) (g : Fin n) :
    Pair pr 1 w log (out.2 g).1 (out.2 g).2 := by
  induction n generalizing pre with
  | zero => exact Fin.elim0 g
  | succ n ih =>
    rw [challenges] at ok
    obtain ⟨y,hy,rest⟩ := split ok
    obtain ⟨z,hz,rest⟩ := split rest
    obtain ⟨tail,ht,last⟩ := split rest
    rw [← returned last]
    cases g using Fin.cases with
    | succ j => exact ih (fun i => inc i.succ) ht j
    | zero =>
      cases attempts with
      | zero =>
        have no : (none : Option (Input × WhirGoldFour.K)) = some z := hz.1
        contradiction
      | succ k =>
        rw [retry] at hz
        obtain ⟨v,hv,after⟩ := split hz
        obtain ⟨sz,sub⟩ := WhirGateLoop.receipt (sampled pr fuel hy)
        have pair : Pair pr 1 w log y.2 v.2 :=
          ⟨0,pre,y.1,y.1,v.1,sampled pr fuel hy,sub,by simpa [distance] using sz,
            sampled pr fuel hv⟩
        rw [ite_eq_left (accepted pool _ zero (inc 0) _ _ (clear _ _ pair))] at after
        rw [← returned after]
        exact pair

variable {s : Setup} {r n m : ℕ} (x : Plan s r)

theorem branch (tables : Includes pool (rows s.keys))
    (sub : candidates x ⊆ pool)
    {p : Parent} {c chain : Chain s n m} {a : Memory} {f : Flags s}
    {data : Data s} {msg : Message data} {out : Built} {obs : List Observation}
    (run : Run w (produce pr fuel attempts p c a x f data msg) (chain,out) obs)
    (seen : obs.Sublist log) :
    Avoids x chain.stage.draws := by
  obtain ⟨base,z,_,gen,_,rfl,_⟩ :=
    (WhirHonestBranchProducer.exact_run pr fuel attempts p c a x f data msg).mp run
  obtain ⟨first,_,_,l0,l1,l2,l3,_,draw,_,_,_,rfl⟩ :=
    WhirHonestDeltaSampler.recorded pr fuel attempts p c a x f _ gen
  have inc : l1.Sublist log :=
    (List.sublist_append_left l1 l2).trans ((List.sublist_append_right l0 _).trans
      ((List.sublist_append_left _ (l3 ++ [])).trans seen))
  have complete : Passed w log (challenges pr fuel attempts _ (rows s.keys)
      (WhirDeltaParent.child pr p w).input) (first,base.stage.draws) :=
    And.intro (passed draw).1 ((passed draw).2.trans inc)
  intro g hit
  exact clear _ _ (recorded zero clear tables complete g) (covers x sub g _ _ hit)

end
end FormalProof4FHE.HasteBoots.WhirHonestFirstGuard
