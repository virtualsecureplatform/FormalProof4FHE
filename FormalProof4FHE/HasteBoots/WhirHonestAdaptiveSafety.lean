module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveSumcheck
public import FormalProof4FHE.HasteBoots.WhirHonestJointChain
public import FormalProof4FHE.HasteBoots.WhirHonestJointState

@[expose] public section
/-! Sumcheck safety on the selected branch, sharing cache recovery with the
other WHIR checks. No restriction on the range of the selector is needed. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveSafety
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirForkExecution (split returned)
open WhirKeyCache (Decoded)
open WhirCausalGamma (carry)
open WhirNonceLocator (constant)
open WhirRepresentative (Geometry final step)
open WhirTrialCoverage (aux w1 w2 w3)
open WhirForkVerifier (stage inst)
open WhirCausalTrace (selectors)
open WhirDynamicSchedule (loc1 loc2 loc3)
open WhirNonceOffsets (initial)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveRounds (start residual)
open WhirHonestJointPlan (Setup program joined)
open WhirHonestNonceScope (Guarded)
open WhirHonestAdaptiveSumcheck (Agrees phase alpha extend)
open WhirCausalSafety (first beginAt loss)
open WhirGateLoop (receipt)
noncomputable section

variable {n m k g : ℕ} [NeZero k] {X : Type} (pre : OracleProgram.Program X)
    (choose : X → Setup n m k g) (pr ctx : Digest) (q : ℕ)

set_option maxHeartbeats 2400000 in
theorem machine (guarded : Guarded pre) :
    ∃ exc : Set World, law exc ≤ loss q ∧ ∀ w ∉ exc,
      let v := joined pre choose pr ctx q (answer pre w)
      w ∉ residual v → WhirHonestJointChain.safe v w := by
  let pick := joined pre choose pr ctx q
  let joint := program pre choose pr ctx q
  let branch := fun x => start (pick x)
  let cfg := fun x => aux pr (pick x).pub (pick x).z q
  let l := fun x => initial pr (pick x).pub
  let l0 := fun x => constant (l x)
  let l1 := fun x => loc1 pr (l x)
  let l2 := fun x => loc2 pr (l x)
  let l3 := fun x => loc3 pr (l x)
  let p0 := fun x => first pr (pick x).pub
  let p1 := fun x => carry pr 0 (l0 x) (p0 x) (l1 x) (cfg x).first.toConfig Decoded.first
  let p2 := fun x => carry pr 1 (l1 x) (p1 x) (l2 x) (cfg x).second.toConfig Decoded.second
  let p3 := fun x => carry pr 2 (l2 x) (p2 x) (l3 x) (cfg x).third.toConfig Decoded.third
  let sel := fun x => selectors pr (pick x).pub
  obtain ⟨e0,b0,h0⟩ := phase pre joint branch q pr ctx sel 0 l0 p0 (fun x => (cfg x).first)
    (fun _ => rfl) l1 (fun x => (cfg x).second.toConfig) Decoded.first (by decide) guarded
  obtain ⟨e1,b1,h1⟩ := phase pre joint branch q pr ctx sel 1 l1 p1 (fun x => (cfg x).second)
    (fun _ => rfl) l2 (fun x => (cfg x).third.toConfig) Decoded.second (by decide) guarded
  obtain ⟨e2,b2,h2⟩ := phase pre joint branch q pr ctx sel 2 l2 p2 (fun x => (cfg x).third)
    (fun _ => rfl) l3 (fun x => (cfg x).last) Decoded.third (by decide) guarded
  obtain ⟨e3,b3,h3⟩ := alpha pre joint branch q pr ctx sel 3 l3 p3 (fun x => (cfg x).last) guarded
  refine ⟨WhirTotalView.bad ∪ ((e0 ∪ e1) ∪ (e2 ∪ e3)),
    (measure_union_le _ _).trans (add_le_add (WhirTotalView.null.le.trans bot_le)
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add b0 b1))
        ((measure_union_le _ _).trans (add_le_add b2 b3))))),?_⟩
  intro w outside v recovered a wire o r hit
  simp only [Set.mem_union,not_or] at outside
  obtain ⟨good,⟨n0,n1⟩,n2,n3⟩ := outside
  let pub := v.pub
  let z := v.z
  let fuel := v.fuel
  let init := v.init
  let c := cfg (answer pre w)
  let st := start v
  have ready : WhirCausalTrace.Ready pr pub z q fuel init w :=
    not_not.mp fun h => recovered (.inl h)
  obtain ⟨stable,clean⟩ := ready
  have done := (WhirHonestJointPlan.accepted pre choose pr ctx q w a wire o).mp hit.1
  have budget := ((WhirHonestJointState.split pre choose pr ctx q w _).mp done).1
  have agree : Agrees pre joint branch q pr ctx sel w :=
    ⟨(Nat.le_add_right _ _).trans budget,
      congrArg Prod.snd (WhirHonestJointPlan.execution pre choose pr ctx q w),stable,good⟩
  obtain ⟨mid,rest⟩ := WhirCausalTrace.parts pr pub z q fuel init hit
  have len := WhirNonceOffsets.start pr pub (step k) st q mid
  obtain ⟨acc⟩ := WhirForkVerifier.replay pr pub a wire (step k) st q mid
  have front : acc.path.child.head? = some 0 := by
    obtain ⟨_,eq⟩ := WhirAuxFork.child_header pr a w
    rw [acc.initial,eq]
    rfl
  have head1 := extend (extend front (List.prefix_append _ _)) (receipt acc.path.first).2
  have head2 := extend (extend head1 (List.prefix_append _ _)) (receipt acc.path.second).2
  have head3 := extend (extend head2 (List.prefix_append _ _)) (receipt acc.path.third).2
  have head := extend (extend head3 (List.prefix_append _ _)) (receipt acc.path.fourth).2
  rw [acc.post] at head
  obtain ⟨x,hx,rest⟩ := split rest
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨v,hv,rest⟩ := split rest
  obtain ⟨_,hl,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  have pos0 := WhirNonceLocator.beginAt len
  have pos1 := WhirNonceLocator.advance _ 0 hx pos0
  have pos2 := WhirNonceLocator.advance _ 1 hy pos1
  have pos3 := WhirNonceLocator.advance _ 2 hv pos2
  have read := WhirCausalTrace.correct pr pub z q fuel init hit clean
  let i := inst pub a wire (stage pub a wire o.batch o.lin o.fold) o.beta
  have auth := WhirCausalPull.first (step k) st (inst := i) (aux := c)
    (op := wire.proof.firstPath) o.eta clean acc.prepared hx
  have f0 := beginAt pr pub z q fuel init hit clean good
  obtain ⟨a0,g0,next1,f1⟩ := h0 w n0 agree hx head pos0 pos1 f0 auth
    (dst := w1 pub (final z pr pub q fuel init w) wire) (fun x => (read x).2.1)
  obtain ⟨a1,g1,next2,f2⟩ := h1 w n1 agree hy next1 pos1 pos2 f1
    (WhirCausalPull.middle (step k) st clean hy)
    (dst := w2 pub (final z pr pub q fuel init w) wire) (fun x => (read x).2.2.1)
  obtain ⟨a2,g2,next3,f3⟩ := h2 w n2 agree hv next2 pos2 pos3 f2
    (WhirCausalPull.middle (step k) st clean hv)
    (dst := w3 pub (final z pr pub q fuel init w) wire) (fun x => (read x).2.2.2)
  exact ⟨a0,g0,a1,g1,a2,g2,h3 w n3 agree hl next3 pos3 f3⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveSafety
