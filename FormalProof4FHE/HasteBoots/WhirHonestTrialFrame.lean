module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptivePrefix
public import FormalProof4FHE.HasteBoots.WhirCausalQueries

@[expose] public section
/-! Bind each seed to the leading protocol frame, starting at the child fork. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestTrialFrame
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirForkVerifier (Wire Output)
open WhirForkPath (Public)
open WhirForkExecution (Passed Check split returned sampled)
open WhirAuxFork (Parent)
open WhirRepresentative (Geometry step final Reached)
open WhirCausalTrace (prog parts)
open WhirContinuation (Trace)
open WhirTrialCoverage (a0 a1 a2 a3)
open WhirHonestAdaptivePrefix (Framed)
open WhirGateLoop (receipt)
noncomputable section

variable {S R : Type} {g n m k q fuel : ℕ} {u : World} {log : List Observation}

private theorem extend {x y : Input} (head : x.head? = some 0) (sub : x <+: y) :
    y.head? = some 0 := by
  obtain ⟨z,rfl⟩ := sub
  cases x with
  | nil => cases head
  | cons => exact head

private theorem append {x : Input} (head : x.head? = some 0) (tail : Input) :
    (x ++ tail).head? = some 0 := extend head (List.prefix_append _ _)

private theorem round {j b d t r : ℕ} {edge : WhirOodBinding.Edge S R q b j d t g}
    {s : WhirSharedSumcheck.State K} {pre : Input}
    {p : WhirProofLoop.Stage j} {o : WhirProofLoop.Output j} {opening : List ℕ → Check Unit}
    (ok : Passed u log (WhirProofLoop.roundProgram r fuel q edge s pre p opening) o)
    (head : pre.head? = some 0) :
    Framed u o.reply.queries.seed ∧ o.reply.post.head? = some 0 := by
  obtain ⟨run,sub⟩ := WhirCausalMachine.messages ok
  have mid := extend head (WhirAlphaPlan.reads _ _ _ run).1
  refine ⟨?_,extend (append mid _) sub⟩
  obtain ⟨xs,_,rest⟩ := split ok
  obtain ⟨_,he,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨pt,hp,rest⟩ := split he
  obtain ⟨_,ha,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  have point := extend (append mid _) (receipt (sampled edge.profile fuel hp)).2
  exact ⟨_,append point _,(WhirProofRounds.drawn ha).1.symm⟩

variable (pr : Digest) [NeZero k] (pub : Public n m k) (z : Geometry g)
    (q fuel : ℕ) (init : Check (Parent × Wire k))

theorem machine {a : Parent} {p : Wire k} {o : Output k} {tr : Trace}
    (hit : Reached z pr pub q fuel init u a p o tr) :
    let c := final z pr pub q fuel init u
    Framed u (a0 pr pub z q c a p o tr).seed ∧
    Framed u (a1 pr pub z q c p tr).seed ∧
    Framed u (a2 pr pub z q c p tr).seed ∧
    Framed u (a3 pr pub u c p tr).seed := by
  obtain ⟨mid,tail⟩ := parts pr pub z q fuel init hit
  obtain ⟨acc⟩ := WhirForkVerifier.replay pr pub a p (step k) (prog pr pub z q fuel init) q mid
  have start : acc.path.child.head? = some 0 := by
    obtain ⟨_,eq⟩ := WhirAuxFork.child_header pr a u
    rw [acc.initial,eq]
    rfl
  have h1 := extend (append start _) (receipt acc.path.first).2
  have h2 := extend (append h1 _) (receipt acc.path.second).2
  have h3 := extend (append h2 _) (receipt acc.path.third).2
  have h4 := extend (append h3 _) (receipt acc.path.fourth).2
  rw [acc.post] at h4
  obtain ⟨x,hx,rest⟩ := split tail
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨v,hv,rest⟩ := split rest
  obtain ⟨r,last,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  obtain ⟨f0,p0⟩ := round hx h4
  obtain ⟨f1,p1⟩ := round hy p0
  obtain ⟨f2,p2⟩ := round hv p1
  have p3 := extend p2 (WhirAlphaPlan.reads _ _ _ last).1
  exact ⟨f0,f1,f2,WhirProofRounds.commit p.proof.final (WhirContinuation.endInput pr v r),
    append p3 _,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestTrialFrame
