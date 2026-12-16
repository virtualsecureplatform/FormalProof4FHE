module
public import FormalProof4FHE.HasteBoots.WhirHonestFoldTests

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestJointFold
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirForkVerifier (Wire Output)
open WhirForkPath (Public)
open WhirForkExecution (Check split returned)
open WhirAuxFork (Parent)
open WhirRepresentative (Geometry step setup empty final Reached)
open WhirCausalTrace (prog parts selectors)
open WhirSharedMachine (history)
open WhirNonceOffsets (initial)
open WhirInitialReplay (offset)
open WhirGateLoop (receipt)
open WhirCausalMachine (messages subkey eta Folds)
open WhirHonestAdaptiveRounds (Plan start reached cfg)
open WhirHonestJointPlan (Setup joined program execution)
open WhirHonestJointOod (fixed)
open WhirHonestFoldTests (tests)
open WhirGroundQueries (answer)
noncomputable section

variable {n m k g : ℕ} [NeZero k] {X : Type} (pre : OracleProgram.Program X)
    (choose : X → Setup n m k g) (pr ctx : Digest) (q : ℕ) (z : Geometry g)

def good (v : Plan n m k g) (u : World) :=
  ∀ a p o tr, reached v u a p o tr →
    Folds v.pr v.pub v.z v.q (final v.z v.pr v.pub v.q v.fuel v.init u) a p o tr

private theorem apply_tests (pub : Public n m k) (fuel : ℕ) (init : Check (Parent × Wire k))
    (u : World) (h : tests pr pub.ctx (selectors pr pub) q (initial pr pub) (offset pr pub)
      (setup pr pub q (empty z)) (history (step k) q (prog pr pub z q fuel init) u).2
      (final z pr pub q fuel init u) u) :
    ∀ a p o tr, Reached z pr pub q fuel init u a p o tr →
      Folds pr pub z q (final z pr pub q fuel init u) a p o tr := by
  intro a p o tr hit
  let s := prog pr pub z q fuel init
  obtain ⟨clean,good,h0,h1,h2,h3⟩ := h
  have correct := WhirCausalTrace.correct pr pub z q fuel init hit clean
  obtain ⟨mid,tail⟩ := parts pr pub z q fuel init hit
  have len := WhirNonceOffsets.start pr pub (step k) s q mid
  obtain ⟨acc⟩ := WhirForkVerifier.replay pr pub a p (step k) s q mid
  have draw := acc.path.fourth
  rw [acc.key,acc.eta,acc.post] at draw
  obtain ⟨x,hx,rest⟩ := split tail
  obtain ⟨y,hy,rest⟩ := split rest
  obtain ⟨v,hv,rest⟩ := split rest
  obtain ⟨_,last,rest⟩ := split rest
  obtain ⟨_,_,ret⟩ := split rest
  obtain rfl := returned ret
  have l0 := WhirNonceLocator.beginAt len
  have l1 := WhirNonceLocator.advance _ 0 hx l0
  have l2 := WhirNonceLocator.advance _ 1 hy l1
  have l3 := WhirNonceLocator.advance _ 2 hv l2
  obtain ⟨ax,sx⟩ := messages hx
  obtain ⟨ay,sy⟩ := messages hy
  obtain ⟨av,sv⟩ := messages hv
  refine ⟨h0 fuel _ _ _ _ _ ax l0 ?_,
    h1 fuel _ _ _ _ _ ay l1 ?_,
    h2 fuel _ _ _ _ _ av l2 ?_,
    h3 fuel _ _ _ _ _ last l3 ?_⟩
  · intro key sub
    have eq := ((correct _).1 (subkey pr ((receipt draw).2.trans sub))).2
    exact (congrFun eq _).trans (congrArg _ (eta pr pub draw len sub good))
  · exact fun _ sub => (correct _).2.1 (subkey pr (sx.trans sub))
  · exact fun _ sub => (correct _).2.2.1 (subkey pr (sy.trans sub))
  · exact fun _ sub => (correct _).2.2.2 (subkey pr (sv.trans sub))


private theorem common (a b : Public n m k) (log : List Observation)
    (c : WhirMultiProof.Cache) (u : World) :
    tests pr ctx (selectors pr a) q (initial pr a) (offset pr a)
      (setup pr a q (empty z)) log c u =
    tests pr ctx (selectors pr b) q (initial pr b) (offset pr b)
      (setup pr b q (empty z)) log c u := by
  have len : initial pr a = initial pr b := rfl
  have off : offset pr a = offset pr b := rfl
  rw [len,off,WhirHonestJointPlan.same_selectors pr a b]
  unfold setup
  apply WhirHonestFoldTests.same
  exact Eq.trans (b := z.w) rfl rfl

theorem machine (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ 1 / 2^140 ∧ ∀ u ∉ exc,
      good (joined pre (fixed choose z) pr ctx q (answer pre u)) u := by
  let a := (choose (answer pre (fun _ => 0))).pub
  let s := program pre (fixed choose z) pr ctx q
  obtain ⟨e,se,he⟩ := WhirHonestFoldTests.bound pr ctx (selectors pr a) (step k) s q
    (initial pr a) (offset pr a) (setup pr a q (empty z)) hq
  refine ⟨e,se,?_⟩
  intro u out
  let v := joined pre (fixed choose z) pr ctx q (answer pre u)
  apply apply_tests pr q z v.pub v.fuel v.init u
  have eq := congrArg Prod.snd (execution pre (fixed choose z) pr ctx q u)
  change tests pr ctx (selectors pr v.pub) q (initial pr v.pub) (offset pr v.pub)
    (setup pr v.pub q (empty z)) (history (step k) q (start v) u).2
    (WhirMerkleCache.cache (step k) (start v) q u) u
  rw [common pr ctx q z v.pub a,WhirPrefixCongruence.logs q eq,
    WhirPrefixCongruence.cache_same q eq]
  exact he u out

end
end FormalProof4FHE.HasteBoots.WhirHonestJointFold
