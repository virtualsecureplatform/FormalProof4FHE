module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveChain
public import FormalProof4FHE.HasteBoots.WhirCausalExtraction

@[expose] public section
/-! Recover the grouped opening and the source word frozen before eta
from the same adaptive chain event on the joint machine. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestAdaptiveExtraction
open WhirForkExecution (split)
open WhirContinuation (markers)
open WhirSharedSumcheck (etaTag)
open WhirForkVerifier (Wire Output stage inst)
open WhirAuxFork (Parent)
open WhirCacheAgreement (oldAt)
open WhirSharedPath (sourceWord)
open WhirTrialCoverage (aux)
open WhirHonestAdaptiveRounds (Plan start)
open WhirLifetimeSearch (path)
open WhirRepresentative (final)
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGroundQueries (answer)
open WhirHonestJointPlan (Setup program joined)
open WhirHonestJointOod (fixed)
open WhirHonestAdaptiveRounds (reached)
open WhirHonestJointChain (linked link)
open WhirHonestNonceScope (Guarded trials)
open WhirRepresentative (Geometry step)
open WhirSharedMachine (history)
open WhirRoundChain (Chain)
open WhirHonestQueryState (State collectState)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
noncomputable section

variable {n m k g : ℕ} [NeZero k] {X : Type} (pre : OracleProgram.Program X)
    (choose : X → Setup n m k g) (pr ctx : Digest) (q : ℕ) (z : Geometry g)

def Direct (joint : OracleProgram.Program (Option (WhirForkVerifier.Result k))) (w : World)
    (cfg : WhirOodBinding.Config 15 2 13 106 g) (i : WhirSharedPath.Instance)
    (old : WhirMultiProof.Cache) (d : WhirBatchBridge.Data) (beta eta : WhirGoldFour.K) :=
  WhirOodBinding.Holds (cfg.src (sourceWord i old eta)) (WhirSharedPath.initialState i d beta eta) ∧
    ∃ tab blocks js, WhirGroupSlots.Checked i.groups tab i.commitments
      (WhirMerkleCache.cache (step k) joint q w) blocks js

private theorem extract (v : Plan n m k g) (w : World)
    (joint : OracleProgram.Program (Option (WhirForkVerifier.Result k)))
    (logs : path (start v) w = path joint w)
    (ready : WhirCausalTrace.Ready v.pr v.pub v.z v.q v.fuel v.init w)
    (a : Parent) (p : Wire k) (o : Output k) (r : WhirContinuation.Trace)
    (hit : reached v w a p o r)
    (chain : Chain v.pr v.pub v.z v.q w (final v.z v.pr v.pub v.q v.fuel v.init w) a p o r) :
    let old := oldAt (step k) joint v.q v.pr etaTag o.preEta w
    let d := stage v.pub a p o.batch o.lin o.fold
    let i := inst v.pub a p d o.beta
    Direct v.q joint w (aux v.pr v.pub v.z v.q).first.toConfig i old d o.beta o.eta := by
  intro old d i
  obtain ⟨mid,rest⟩ := WhirCausalTrace.parts v.pr v.pub v.z v.q v.fuel v.init hit
  obtain ⟨h⟩ := WhirForkVerifier.replay v.pr v.pub a p (step k) (start v) v.q mid
  obtain ⟨_,hx,_⟩ := split rest
  have group := (WhirProofProgram.base_ok (step k) (start v) v.q w h.prepared
    (WhirCausalPull.opened hx)).group
  unfold Direct
  rw [← WhirPrefixCongruence.cache_same v.q logs]
  refine ⟨?_,_,_,_,group⟩
  have eq : sourceWord i old o.eta = sourceWord i (final v.z v.pr v.pub v.q v.fuel v.init w) o.eta := by
    unfold old oldAt
    rw [← WhirPrefixCongruence.frozen v.q logs]
    exact WhirCausalExtraction.oldWord v.pr v.pub v.z v.q v.fuel v.init hit ready
  rw [eq]
  obtain ⟨j,_,_,_,cert,_⟩ := chain
  exact ⟨j,cert.nearby,cert.correct⟩

def detailed (w : World) :=
  let v := joined pre (fixed choose z) pr ctx q (answer pre w)
  let joint := program pre (fixed choose z) pr ctx q
  ∀ a p o, (history (step k) q joint w).1 = .inr (some (a,p,o)) →
    let old := oldAt (step k) joint q pr etaTag o.preEta w
    let d := stage v.pub a p o.batch o.lin o.fold
    let i := inst v.pub a p d o.beta
    Direct q joint w (aux pr v.pub z q).first.toConfig i old d o.beta o.eta ∧
    ∃ tr, reached v w a p o tr ∧
      Chain pr v.pub z q w (WhirMerkleCache.cache (step k) joint q w) a p o tr

def verified (w : World) :=
  let v := joined pre (fixed choose z) pr ctx q (answer pre w)
  let joint := program pre (fixed choose z) pr ctx q
  ∀ a p o, (history (step k) q joint w).1 = .inr (some (a,p,o)) →
    let old := oldAt (step k) joint q pr etaTag o.preEta w
    let d := stage v.pub a p o.batch o.lin o.fold
    let i := inst v.pub a p d o.beta
    WhirForkPath.Evidence (step k) joint q (markers (k := k) ctx) w
      (aux pr v.pub z q) i old d o.beta o.eta ∧
    ∃ tr, reached v w a p o tr ∧
      Chain pr v.pub z q w (WhirMerkleCache.cache (step k) joint q w) a p o tr

theorem direct (guarded : Guarded pre) (hq : q ≤ 2^46) :
    ∃ e : Set World, law e ≤ WhirRoundChain.price q g ∧ ∀ w ∉ e, detailed pre choose pr ctx q z w := by
  obtain ⟨e,se,he⟩ := WhirHonestAdaptiveChain.machine pre choose pr ctx q z guarded hq
  refine ⟨e,se,?_⟩
  intro w out a p o hit
  let v := joined pre (fixed choose z) pr ctx q (answer pre w)
  have logs := congrArg Prod.snd (WhirHonestJointPlan.execution pre (fixed choose z) pr ctx q w)
  obtain ⟨ready,ok⟩ := he w out
  have acc := (WhirHonestJointPlan.accepted pre (fixed choose z) pr ctx q w a p o).mpr hit
  obtain ⟨tr,reach,chain⟩ := ok a p o acc
  refine ⟨extract v w _ logs ready a p o tr reach chain,tr,reach,?_⟩
  rw [← WhirHonestJointPlan.cache pre (fixed choose z) pr ctx q w]
  exact chain

theorem machine (guarded : Guarded pre) (hq : q ≤ 2^46) :
    ∃ e : Set World, law e ≤ WhirRoundChain.price q g ∧ ∀ w ∉ e, verified pre choose pr ctx q z w := by
  obtain ⟨e,se,he⟩ := direct pre choose pr ctx q z guarded hq
  refine ⟨e,se,?_⟩
  intro w out a p o hit
  obtain ⟨opening,chain⟩ := he w out a p o hit
  exact ⟨Or.inr opening,chain⟩

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q h : ℕ} (aux : Auxiliary S R Q h) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

theorem state (select : State → Setup n m k g) (hq : q ≤ 2^46) :
    ∃ e : Set World, law e ≤ 1 / 2^(67+g) ∧ ∀ w ∉ e,
      verified (collectState u recipes space aux l fields) select pr ctx q z w := by
  obtain ⟨e,se,he⟩ := machine _ select pr ctx q z
    (WhirHonestNonceState.guarded u recipes space aux l fields) hq
  exact ⟨e,se.trans (min_le_left _ _),he⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestAdaptiveExtraction
