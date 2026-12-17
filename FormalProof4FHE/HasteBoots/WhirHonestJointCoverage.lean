module
public import FormalProof4FHE.HasteBoots.WhirHonestJointPlan

@[expose] public section
/-! Reconstruct all four trials directly on a program with the same realized history. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestJointCoverage
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirProofLoop (challenges)
open WhirForkVerifier (Wire Output stage inst)
open WhirForkPath (Public)
open WhirForkExecution (Passed Check split returned)
open WhirAuxFork (Parent)
open WhirMultiProof (Cache extWord)
open WhirNonceLocator (constant)
open WhirDynamicSchedule (loc1 loc2 loc3)
open WhirRepresentative (Geometry step setup empty final Reached)
open WhirCausalTrace (prog parts selectors Ready frozen)
open WhirContinuation (Trace endInput)
open WhirSharedMachine (history)
open WhirNonceOffsets (initial)
open WhirSharedPath (sourceWord)
open WhirInitialReplay (offset)
open WhirCausalTrial (Covered)
open WhirTrialReplay (pick)
open WhirTrialBuilder (attempt build cover)
open WhirFoldTransfer (valid)
open WhirMerkleCache (cache)
noncomputable section

variable {S R : Type} {g n m k : ℕ} {u : World}

open WhirTrialCoverage (aux a0 a1 a2 a3 finish)
open WhirSharedMachine (shared)
open OracleProgram (Program run)

variable (pr : Digest) [NeZero k] (pub : Public n m k) (z : Geometry g)
    (q : ℕ) (s : Program (Option (WhirForkVerifier.Result k)))

def read0 := pick (step k) s q pr pub.ctx (selectors pr pub)
  (build pr (offset pr pub) (constant (initial pr pub)) 0
    (b := 15) (k := 2) (d := 13) (fun v => v.base)
    (fun v => (aux pr pub z q).second.src v.first)) 106

def read1 := pick (step k) s q pr pub.ctx (selectors pr pub)
  (build pr (offset pr pub) (loc1 pr (initial pr pub)) 1
    (b := 13) (k := 3) (d := 10) (fun v _ => v.first)
    (fun v => (aux pr pub z q).third.src v.second)) 78

def read2 := pick (step k) s q pr pub.ctx (selectors pr pub)
  (build pr (offset pr pub) (loc2 pr (initial pr pub)) 2
    (b := 12) (k := 3) (d := 7) (fun v _ => v.second)
    (fun v => (aux pr pub z q).last.src v.third)) 47

def read3 := pick (step k) s q pr pub.ctx (selectors pr pub)
  (WhirTrialBuilder.last pr (loc3 pr (initial pr pub))) 34

variable (fuel : ℕ) (init : Check (Parent × Wire k))

set_option maxHeartbeats 1800000 in
theorem machine (eq : (run (prog pr pub z q fuel init) (shared u)).run.2 =
    (run s (shared u)).run.2) {a : Parent} {p : Wire k} {o : Output k} {tr : Trace}
    (hit : Reached z pr pub q fuel init u a p o tr)
    (ready : Ready pr pub z q fuel init u)
    (good : u ∉ WhirTotalView.bad)
    (safe : u ∉ WhirSeedPrefix.bad (step k) s q 32) :
    let c := final z pr pub q fuel init u
    Covered (step k) s q (read0 pr pub z q s) 106 (a0 pr pub z q c a p o tr) u ∧
    Covered (step k) s q (read1 pr pub z q s) 78 (a1 pr pub z q c p tr) u ∧
    Covered (step k) s q (read2 pr pub z q s) 47 (a2 pr pub z q c p tr) u ∧
    Covered (step k) s q (read3 pr pub q s) 34 (a3 pr pub u c p tr) u ∧
    valid (aux pr pub z q).last.w 6 34 g (a3 pr pub u c p tr) u := by
  intro c
  have seen (x : Input) (h : WhirSharedMachine.seen (step k) x q s u = true) :
      WhirCausalTrace.Matches pub c a p o tr x (WhirKeyCache.decode pr pub.ctx (selectors pr pub) x
        (WhirStoppedCache.frozenCache (step k) s q x u)) := by
    unfold WhirSharedMachine.seen at h
    rw [← WhirPrefixCongruence.logs q eq] at h
    rw [← WhirPrefixCongruence.frozen q eq]
    exact frozen pr pub z q fuel init hit ready x h
  have clean : ¬ WhirMultiProof.Collision (cache (step k) s q u) := by
    rw [← WhirPrefixCongruence.cache_same q eq]
    exact ready.2
  obtain ⟨mid,tail⟩ := parts pr pub z q fuel init hit
  rw [WhirPrefixCongruence.logs q eq] at mid tail
  have len := WhirNonceOffsets.start pr pub (step k) s q mid
  obtain ⟨acc⟩ := WhirForkVerifier.replay pr pub a p (step k) s q mid
  have draw := acc.path.fourth
  rw [acc.key,acc.eta,acc.post] at draw
  obtain ⟨x,hx,rest⟩ := split tail
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨v,hv,rest⟩ := split rest
  obtain ⟨r,last,rest⟩ := split rest
  obtain ⟨_,endOk,ret⟩ := split rest
  obtain rfl := returned ret
  have l0 := WhirNonceLocator.beginAt len
  have l1 := WhirNonceLocator.advance _ 0 hx l0
  have l2 := WhirNonceLocator.advance _ 1 hy l1
  have l3 := WhirNonceLocator.advance _ 2 hv l2
  have sx := (WhirCausalMachine.messages hx).2
  have sy := (WhirCausalMachine.messages hy).2
  have sv := (WhirCausalMachine.messages hv).2
  obtain ⟨ans,hd,_⟩ := split endOk
  let cfg := aux pr pub z q
  let sel := selectors pr pub
  let off := offset pr pub
  let l := initial pr pub
  refine ⟨?_,?_,?_,?_,by
    have h := finish (step k) s q clean endOk
    rw [← WhirPrefixCongruence.cache_same q eq] at h
    exact h⟩
  · refine cover (step k) s q pr pub.ctx sel off (constant l) 0 (fun v => v.base)
      (fun v => cfg.second.src v.first) safe good (.inl rfl) rfl hx l0 ?_ ?_
    · intro x xs sub top h
      have eq := ((seen x h).1 ((WhirGateLoop.receipt draw).2.trans sub)).2
      have eta : WhirTotalView.view pr xs (WhirTrialBuilder.etaPlan off) u 0 = o.eta :=
        WhirCausalMachine.eta pr pub draw len top good
      exact (congrFun eq _).trans (congrArg _ eta)
    · exact fun x sub h => congrArg cfg.second.src ((seen x h).2.1 sub)
  · refine cover (step k) s q pr pub.ctx sel off (loc1 pr l) 1 (fun v _ => v.first)
      (fun v => cfg.third.src v.second) safe good (.inr (.inl rfl)) rfl hy l1 ?_ ?_
    · exact fun x _ sub _ h => (seen x h).2.1 (sx.trans sub)
    · exact fun x sub h => congrArg cfg.third.src ((seen x h).2.2.1 sub)
  · refine cover (step k) s q pr pub.ctx sel off (loc2 pr l) 2 (fun v _ => v.second)
      (fun v => cfg.last.src v.third) safe good (.inr (.inr (.inl rfl))) rfl hv l2 ?_ ?_
    · exact fun x _ sub _ h => (seen x h).2.2.1 (sy.trans sub)
    · exact fun x sub h => congrArg cfg.last.src ((seen x h).2.2.2 sub)
  · refine WhirTrialBuilder.terminal (step k) s q pr pub.ctx sel (loc3 pr l)
      safe good last hd l3 ?_
    exact fun x sub h => (seen x h).2.2.2 (sv.trans sub)

end
end FormalProof4FHE.HasteBoots.WhirHonestJointCoverage
