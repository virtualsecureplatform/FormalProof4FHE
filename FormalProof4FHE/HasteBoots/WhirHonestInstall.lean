module
public import FormalProof4FHE.HasteBoots.WhirHonestReplay

@[expose] public section
/-! Install the generated continuation in a wire that reached eta.
The verifier prefix and its full observation log stay unchanged. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestInstall
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirForkPath (Public)
open WhirForkVerifier (Wire Output verify inst stage)
open WhirAuxFork (Parent)
open WhirHonestLoop (Run parts done)
open WhirProofLoop (Proof)
open WhirHonestChain (Setup Nonces build)
open WhirHonestSource (Rows blocks mask)
open WhirOodBinding (Auxiliary)
open WhirGroundQueries (answer)
open WhirContinuation (program check Trace)
noncomputable section

variable {n m k : ℕ} [NeZero k] (pr : Digest) (pub : Public n m k)
    (parent : Parent) (f : Wire k) (o : Output k) (fuel : ℕ)
    (w : World) (log : List Observation)

theorem count (h : Run w (verify pr pub parent f fuel) o log) :
    f.proof.firstPath.paths.length = o.table.keys.length := by
  unfold verify at h
  obtain ⟨_,_,_,_,h,_⟩ := parts h
  obtain ⟨_,_,_,_,h,_⟩ := parts h
  obtain ⟨_,_,_,_,h,_⟩ := parts h
  obtain ⟨_,_,_,_,h,_⟩ := parts h
  obtain ⟨_,_,_,_,h,_⟩ := parts h
  obtain ⟨tab,_,_,prep,h,_⟩ := parts h
  obtain ⟨_,_,_,_,ret,_⟩ := parts h
  rw [← (done ret).1]
  have eq := congrArg Prod.fst prep
  exact ((WhirHonestPrepare.prepared w f.groups (WhirForkCache.commits pub.ctx parent)
    f.proof.firstPath.paths.length tab).mp eq).2.1

theorem same (p : Proof) (len : p.firstPath.paths.length = f.proof.firstPath.paths.length) :
    verify pr pub parent { f with proof := p } fuel = verify pr pub parent f fuel := by
  simp only [verify,stage,inst,len]

def setup (a : Rows) (v : ℕ → K) : Setup :=
  let data := stage pub parent f o.batch o.lin o.fold
  ⟨inst pub parent f data o.beta,o.table,data,a,v,o.beta,o.eta,o.post,fuel⟩

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g)
    (a : Rows) (v : ℕ → K) (ns : Nonces) (p : Proof) (tr : Trace)

def Matches :=
  f.mask = WhirHonestInitial.maskClaim v (stage pub parent f o.batch o.lin o.fold) o.beta ∧
  WhirHonestBase.Committed w pub.ctx o.table (blocks aux.first.w a aux.first.half) f.groups ∧
  f.root = WhirHonestBase.maskRoot w pub.ctx (mask aux.first.w v)

def Accepted :=
  let filled := { f with proof := p }
  let data := stage pub parent filled o.batch o.lin o.fold
  let i := inst pub parent filled data o.beta
  Run w (verify pr pub parent filled fuel) o log ∧
    answer (program aux fuel i data o.beta o.eta o.post filled.proof o.table) w = some tr ∧
    answer (check aux fuel i data o.beta o.eta o.post filled.proof o.table) w = some ()

theorem installed (h : Run w (verify pr pub parent f fuel) o log)
    (opened : let data := stage pub parent f o.batch o.lin o.fold
              WhirAuxBatch.Opened (WhirEtaBase.matrix 15 a data.weights data.sent) o.beta)
    (matching : Matches pub parent f o w aux a v)
    (gen : build aux w (setup pub parent f o fuel a v) ns = some (p,tr)) :
    Accepted pr pub parent f o fuel w log aux p tr := by
  let c := setup pub parent f o fuel a v
  have valid : WhirHonestReplay.Bound aux w c :=
    ⟨opened,WhirClaimWords.computed c.data o.beta f.flags,matching.1,matching.2.1,matching.2.2⟩
  obtain ⟨len,run⟩ := WhirHonestReplay.generated aux w c ns valid p tr gen
  refine ⟨?_,run,?_⟩
  · rw [same pr pub parent f fuel p (len.trans (count pr pub parent f o fuel w log h).symm)]
    exact h
  · rw [check,WhirHonestPrepare.success]
    exact ⟨tr,run,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestInstall
