module
public import FormalProof4FHE.HasteBoots.WhirHonestJointChecks
public import FormalProof4FHE.HasteBoots.WhirRoundChain

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestJointChain
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirRepresentative (Geometry Reached final step)
open WhirForkVerifier (Wire Output stage inst)
open WhirForkExecution (Check split returned)
open WhirForkPath (Public)
open WhirAuxFork (Parent)
open WhirProofLoop (startResponse responseAt)
open WhirContinuation (Trace one two three)
open WhirSharedPath (initialState)
open WhirSharedSumcheck (State)
open WhirMultiProof (Cache)
open WhirTrialCoverage (aux base w1 w2 w3 a0 a1 a2 a3)
open WhirRoundWitness (Certified Joined certify transfer)
open WhirCausalTrace (prog)
open WhirCausalBack (Safe)
open WhirRoundChain (Chain)
open WhirHonestAdaptiveRounds (Plan reached)
open WhirHonestJointChecks (complete)
noncomputable section

variable {n m k g : ℕ} [NeZero k] (pr : Digest) (pub : Public n m k)
    (z : Geometry g) (q fuel : ℕ) (init : Check (Parent × Wire k))

def safe (v : Plan n m k g) (u : World) :=
  ∀ a p o tr, reached v u a p o tr →
    Safe v.pr v.pub v.z v.q (final v.z v.pr v.pub v.q v.fuel v.init u) a p o tr

def linked (v : Plan n m k g) (u : World) :=
  ∀ a p o, WhirRepresentative.Accepted v.z v.pr v.pub v.q v.fuel v.init u a p o →
    ∃ tr, reached v u a p o tr ∧
      Chain v.pr v.pub v.z v.q u (final v.z v.pr v.pub v.q v.fuel v.init u) a p o tr

theorem fixed (hq : q ≤ 2^46) :
    ∃ e : Set World, law e ≤ 1 / 2^163 ∧ ∀ u ∉ e,
      safe (n := n) (m := m) (k := k) (g := g) ⟨pr,pub,z,q,fuel,init⟩ u := by
  obtain ⟨e,se,he⟩ := WhirCausalSafety.safe pr pub z q fuel init hq
  exact ⟨e,se.trans (WhirCausalSafety.numeric q hq),he⟩

set_option maxHeartbeats 1200000 in
private theorem backward (u : World) (he : complete ⟨pr,pub,z,q,fuel,init⟩ u)
    (hf : safe ⟨pr,pub,z,q,fuel,init⟩ u) (a : Parent) (p : Wire k) (o : Output k) (r : Trace)
    (hit : Reached z pr pub q fuel init u a p o r) :
    Chain pr pub z q u (final z pr pub q fuel init u) a p o r := by
  obtain ⟨mid,rest⟩ := WhirCausalTrace.parts pr pub z q fuel init hit
  let st := prog pr pub z q fuel init
  obtain ⟨acc⟩ := WhirForkVerifier.replay pr pub a p (step k) st q mid
  obtain ⟨x,hx,rest⟩ := split rest
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨v,hv,rest⟩ := split rest
  obtain ⟨l,hl,rest⟩ := split rest
  obtain ⟨_,done,ret⟩ := split rest
  obtain rfl := returned ret
  let tr : Trace := ⟨x,y,v,l⟩
  let cfg := aux pr pub z q
  let c := final z pr pub q fuel init u
  let d := stage pub a p o.batch o.lin o.fold
  let i := inst pub a p d o.beta
  obtain ⟨⟨clean,⟨u0,u1,u2⟩,⟨f0,f1,f2,f3⟩,t0,t1,t2,_⟩,valid,enough⟩ :=
    he a p o tr hit
  obtain ⟨a0',g0,a1',g1,a2',g2,a3'⟩ := hf a p o tr hit
  have correct := WhirCausalBack.correct cfg i d o.beta o.eta p.proof tr done
  have sz1 : (one cfg i d o.beta o.eta p.proof x).size = 2^(10+3) := by
    simp only [one,WhirProofLoop.shift,WhirProofLoop.update,WhirSharedSumcheck.Shift.next,
      WhirProofLoop.advance,State.next,initialState]
    norm_num
  have sz2 : (two cfg i d o.beta o.eta p.proof x y).size = 2^(7+3) := by
    simp only [two,WhirProofLoop.shift,WhirProofLoop.update,WhirSharedSumcheck.Shift.next,
      WhirProofLoop.advance,State.next,sz1]
    norm_num
  have sz3 : (three cfg i d o.beta o.eta p.proof x y v).size = 2^(6+1) := by
    simp only [three,WhirProofLoop.shift,WhirProofLoop.update,WhirSharedSumcheck.Shift.next,
      WhirProofLoop.advance,State.next,sz2]
    norm_num
  obtain ⟨j3,c3⟩ := certify cfg.last (a3 pr pub u c p tr)
    (s := three cfg i d o.beta o.eta p.proof x y v) hl rfl sz3 a3' f3 valid enough correct
  obtain ⟨link2,j2,c2⟩ := transfer hv sz2 a2' g2 f2 u2 t2
    (WhirCausalPull.middle (step k) st clean hv) (i := j3) c3.nearby c3.correct
  obtain ⟨link1,j1,c1⟩ := transfer hy sz1 a1' g1 f1 u1 t1
    (WhirCausalPull.middle (step k) st clean hy) (i := j2) c2.nearby c2.correct
  have auth := WhirCausalPull.first (step k) st (inst := i) (aux := cfg)
    (op := p.proof.firstPath) o.eta clean acc.prepared hx
  obtain ⟨link0,j0,c0⟩ := transfer hx rfl a0' g0 f0 u0 t0 auth (i := j1) c1.nearby c1.correct
  exact ⟨j0,j1,j2,j3,c0,link0,c1,link1,c2,link2,c3⟩

theorem link (v : Plan n m k g) (u : World) (he : complete v u) (hf : safe v u) :
    linked v u := by
  intro a p o ok
  let after := fun a p o => WhirForkExecution.next
    (WhirRepresentative.run v.pr v.pub v.q v.fuel (WhirRepresentative.empty v.z) a p o)
    fun _ => .pure (some ())
  obtain ⟨_,_,tail⟩ := WhirForkVerifier.segment v.pr v.pub v.q v.init v.fuel after u a p o ok
  obtain ⟨r,run,_⟩ := split tail
  have hit : reached v u a p o r := ⟨ok,run.1⟩
  exact ⟨r,hit,backward v.pr v.pub v.z v.q v.fuel v.init u he hf a p o r hit⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestJointChain
