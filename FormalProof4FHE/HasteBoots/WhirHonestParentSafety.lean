module
public import FormalProof4FHE.HasteBoots.WhirHonestParentAgreement
public import FormalProof4FHE.HasteBoots.WhirHonestJointChain

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestParentSafety
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirForkVerifier (Wire Output stage inst)
open WhirForkPath (Public)
open WhirForkExecution (Check)
open WhirAuxFork (Parent)
open WhirRepresentative (Geometry setup empty final Reached)
open WhirContinuation (Trace one two three)
open WhirProofLoop (startResponse responseAt)
open WhirSharedPath (Instance initialState sourceWord)
open WhirBatchBridge (Data)
open WhirMultiProof (Cache extWord)
open WhirCausalBack (Safe Alphas Gammas)
open WhirHonestParentAgreement (Agree)
noncomputable section

variable {S R : Type} {n m k g q : ℕ}

private def condition (cfg : WhirOodBinding.Auxiliary S R q g) (ctx : Digest)
    (data : Data) (i : Instance) (c : Cache) (p : Wire k) (o : Output k) (r : Trace) :=
  let s0 := initialState i data o.beta o.eta
  let s1 := one cfg i data o.beta o.eta p.proof r.first
  let s2 := two cfg i data o.beta o.eta p.proof r.first r.second
  let s3 := three cfg i data o.beta o.eta p.proof r.first r.second r.third
  let d1 := cfg.second.src (extWord ctx 1 c p.proof.initial.msg.nextRoot 13 3)
  let d2 := cfg.third.src (extWord ctx 2 c p.proof.second.msg.nextRoot 12 3)
  let d3 := cfg.last.src (extWord ctx 3 c p.proof.third.msg.nextRoot 13 1)
  Alphas (cfg.first.src (sourceWord i c o.eta)) p.proof.initial.checks r.first.trace s0 ∧
  Gammas cfg.first.toConfig d1 p.proof.initial r.first
    (startResponse q cfg o.eta p.proof.firstPath r.first) s0 ∧
  Alphas d1 p.proof.second.checks r.second.trace s1 ∧
  Gammas cfg.second.toConfig d2 p.proof.second r.second
    (responseAt q cfg.second r.second p.proof.secondPath) s1 ∧
  Alphas d2 p.proof.third.checks r.third.trace s2 ∧
  Gammas cfg.third.toConfig d3 p.proof.third r.third
    (responseAt q cfg.third r.third p.proof.thirdPath) s2 ∧
  Alphas d3 p.proof.terminal r.last s3

private theorem independent (l r : WhirFinalPath.Setup S R q g) (eq : l.w = r.w)
    (ctx : Digest) (data : Data) (i : Instance) (c : Cache) (p : Wire k) (o : Output k)
    (tr : Trace) :
    condition (WhirFinalPath.Setup.build q l) ctx data i c p o tr =
      condition (WhirFinalPath.Setup.build q r) ctx data i c p o tr := by
  cases l
  cases r
  cases eq
  rfl

variable [NeZero k] (pr : Digest) (pub other : Public n m k) (z : Geometry g)
    (q fuel : ℕ) (init : Check (Parent × Wire k)) (a : Parent) (p : Wire k)

private theorem present (c : Cache) (o : Output k) (tr : Trace) :
    Safe pr pub z q c a p o tr =
      let data := stage pub a p o.batch o.lin o.fold
      condition (setup pr pub q (empty z)) pub.ctx data (inst pub a p data o.beta) c p o tr := rfl

theorem agreement (eq : Agree pub other a p) (c : Cache) (o : Output k) (tr : Trace) :
    Safe pr pub z q c a p o tr = Safe pr other z q c a p o tr := by
  rw [present,present]
  simp only [inst,eq.1,eq.2]
  unfold setup
  apply independent
  exact Eq.trans (b := z.w) rfl rfl

theorem transfer {u : World} {o : Output k} {tr : Trace}
    (eq : Agree pub other a p) (hit : Reached z pr pub q fuel init u a p o tr)
    (safe : WhirHonestJointChain.safe ⟨pr,other,z,q,fuel,init⟩ u) :
    Safe pr pub z q (final z pr pub q fuel init u) a p o tr := by
  obtain ⟨replay,cache⟩ := WhirHonestParentAgreement.transfer pr pub other z q fuel init a p eq hit
  rw [cache,agreement pr pub other z q a p eq]
  exact safe a p o tr replay

end
end FormalProof4FHE.HasteBoots.WhirHonestParentSafety
