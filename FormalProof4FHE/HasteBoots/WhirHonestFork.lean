module
public import FormalProof4FHE.HasteBoots.WhirHonestGate

@[expose] public section
/-! Generate the verifier prefix through eta in transcript order.
The supplied wire provides the remaining opening data. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFork
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirForkVerifier (Wire Output beginChild stage inst verify)
open WhirAuxFork (Parent)
open WhirAuxWire (multFrame crossFrame)
open WhirAuxBatch (linTag foldTag betaTag)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (suffix)
open WhirForkExecution (Check next scalar)
open WhirMultiplicity (Lookup circuit publicData)
open WhirHonestLoop (Run join parts done pure_run)
open WhirHonestWire (wire)
open WhirHonestBatch (batch)
open WhirGateCubic (Vec)
open WhirGoldFour (K)
noncomputable section

variable {n m k : ℕ} [NeZero k] (pr ctx : Digest) (spec : Parent → Lookup n m k)
    (p : Parent) (a b d : Memory) (seed : Wire k) (fuel : ℕ)

def generate : Check (Wire k × Output k) :=
  let l := spec p
  let pub := publicData ctx spec
  next (beginChild pr p) fun first =>
  next (scalar pr fuel linTag (first.input ++ multFrame l.claims)) fun lin =>
  next (WhirHonestGate.generate pr fuel (circuit l) a lin.2 lin.1) fun checked =>
  next (scalar pr fuel foldTag checked.1) fun fold =>
  let t := checked.2
  let f := wire l a b d lin.2 t.rs t.rho t.zs fold.2 seed
  next (scalar pr fuel betaTag (fold.1 ++ crossFrame f.cross)) fun beta =>
  let data := stage pub p f t lin.2 fold.2
  next (WhirProofProgram.prepare f.groups (WhirForkCache.commits ctx p)
    f.proof.firstPath.paths.length) fun table =>
  let pe := beta.1 ++ suffix (inst pub p f data beta.2)
  next (scalar pr fuel etaTag pe) fun eta =>
    .pure (some (f,⟨t,lin.2,fold.2,beta.2,eta.2,pe,eta.1,table⟩))

def Honest (f : Wire k) (o : Output k) :=
  let t := o.batch
  t.rho ≠ 0 ∧ t = batch (circuit (spec p)) a o.lin t.rs t.rho t.zs ∧
    f = wire (spec p) a b d o.lin t.rs t.rho t.zs o.fold seed

theorem replay {w : World} {log : List Observation} {res : Wire k × Output k}
    (h : Run w (generate pr ctx spec p a b d seed fuel) res log) :
    Run w (verify pr (publicData ctx spec) p res.1 fuel) res.2 log ∧
    Honest spec p a b d seed res.1 res.2 := by
  unfold generate at h
  obtain ⟨first,_,_,h0,t1,rfl⟩ := parts h
  obtain ⟨lin,_,_,h1,t2,rfl⟩ := parts t1
  obtain ⟨checked,_,_,h2,t3,rfl⟩ := parts t2
  obtain ⟨fold,_,_,h3,t4,rfl⟩ := parts t3
  obtain ⟨beta,_,_,h4,t5,rfl⟩ := parts t4
  obtain ⟨table,_,_,h5,t6,rfl⟩ := parts t5
  obtain ⟨eta,_,_,h6,t7,rfl⟩ := parts t6
  obtain ⟨rfl,rfl⟩ := done t7
  obtain ⟨accepted,nz,eq⟩ := WhirHonestGate.accepted _ _ _ _ _ h2
  have proofEq := congrArg WhirHonestGate.proof eq
  rw [proofEq] at accepted
  refine ⟨?_,nz,eq,rfl⟩
  unfold verify
  exact join h0 (join h1 (join accepted (join h3 (join h4 (join h5 (join h6 (pure_run _ _)))))))

theorem opened {f : Wire k} {o : Output k} (honest : Honest spec p a b d seed f o)
    (ok : WhirRadixRows.Valid (circuit (spec p)) a (WhirPbsWord.memory (circuit (spec p)) a))
    (br : WhirDeltaGroups.Separated (spec p).br 1 a b)
    (ks : WhirDeltaGroups.Separated (spec p).ks 2 a d) :
    let t := stage (publicData ctx spec) p f o.batch o.lin o.fold
    WhirAuxBatch.Opened (WhirEtaBase.matrix 15 (WhirHonestMatrix.base (circuit (spec p)) a b d)
      t.weights t.sent) o.beta := by
  obtain ⟨nz,eq,rfl⟩ := honest
  rw [eq]
  exact WhirHonestWire.opened a b d o.lin o.batch.rs o.batch.rho o.batch.zs o.fold
    ctx spec p seed o.beta nz ok br ks

end
end FormalProof4FHE.HasteBoots.WhirHonestFork
