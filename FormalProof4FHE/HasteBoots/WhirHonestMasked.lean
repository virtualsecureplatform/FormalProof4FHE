module
public import FormalProof4FHE.HasteBoots.WhirHonestInstall
public import FormalProof4FHE.HasteBoots.WhirHonestFailure

@[expose] public section
/-! Fill the mask commitment and claim before drawing eta. Preparation
sees the path count computed from the descriptors. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMasked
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
open WhirGoldFour (K)
open WhirGroupSlots (Info fill empty)
open WhirHonestInitial (maskClaim)
open WhirHonestSource (mask)
open WhirHonestBase (maskRoot)
noncomputable section

def count (d : Info) := ((fill d empty (List.ofFn id)).getD empty).keys.length

theorem counted (d : Info) (tab : WhirGroupSlots.Table) (h : WhirGroupSlots.Accepted d tab) :
    count d = tab.keys.length := by rw [count,h.1]; rfl

variable {n m k : ℕ} [NeZero k] (pr ctx : Digest) (spec : Parent → Lookup n m k)
    (p : Parent) (a b d : Memory) (seed : Wire k) (fuel : ℕ)
    (w : World) (omega : K) (v : ℕ → K)

def update (data : WhirBatchBridge.Data) (beta : K) : Wire k :=
  { seed with
    root := maskRoot w ctx (mask omega v)
    mask := maskClaim v data beta
    proof := { seed.proof with firstPath := { seed.proof.firstPath with
      paths := List.replicate (count seed.groups) [] } } }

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
  let fixed := update ctx seed w omega v data beta.2
  let out := wire l a b d lin.2 t.rs t.rho t.zs fold.2 fixed
  next (WhirProofProgram.prepare out.groups (WhirForkCache.commits ctx p)
    out.proof.firstPath.paths.length) fun table =>
  let pe := beta.1 ++ suffix (inst pub p out data beta.2)
  next (scalar pr fuel etaTag pe) fun eta =>
    .pure (some (out,⟨t,lin.2,fold.2,beta.2,eta.2,pe,eta.1,table⟩))

theorem replay {log : List Observation} {f : Wire k} {o : Output k}
    (h : Run w (generate pr ctx spec p a b d seed fuel w omega v) (f,o) log) :
    let pub := publicData ctx spec
    let data := stage pub p f o.batch o.lin o.fold
    let fixed := update ctx seed w omega v data o.beta
    Run w (WhirHonestFork.generate pr ctx spec p a b d fixed fuel) (f,o) log ∧
    WhirGroupSlots.Accepted seed.groups o.table ∧
    f.groups = seed.groups ∧ f.mask = maskClaim v data o.beta ∧
    f.root = maskRoot w ctx (mask omega v) := by
  unfold generate at h
  obtain ⟨first,_,_,h0,t1,rfl⟩ := parts h
  obtain ⟨lin,_,_,h1,t2,rfl⟩ := parts t1
  obtain ⟨checked,_,_,h2,t3,rfl⟩ := parts t2
  obtain ⟨fold,_,_,h3,t4,rfl⟩ := parts t3
  obtain ⟨beta,_,_,h4,t5,rfl⟩ := parts t4
  obtain ⟨tab,_,_,h5,t6,rfl⟩ := parts t5
  obtain ⟨eta,_,_,h6,t7,rfl⟩ := parts t6
  obtain ⟨eq,rfl⟩ := done t7
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have prep := ((WhirHonestPrepare.prepared w seed.groups (WhirForkCache.commits ctx p)
    (List.replicate (count seed.groups) ([] : List Digest)).length tab).mp (congrArg Prod.fst h5)).1
  simp only [stage,wire,update,and_true]
  refine ⟨?_,prep⟩
  unfold WhirHonestFork.generate
  exact join h0 (join h1 (join h2 (join h3 (join h4 (join h5 (join h6 (pure_run _ _)))))))

end
end FormalProof4FHE.HasteBoots.WhirHonestMasked
