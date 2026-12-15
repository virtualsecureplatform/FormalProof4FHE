module
public import FormalProof4FHE.HasteBoots.WhirHonestGateHistory

@[expose] public section
/-! Isolate exactly the scalar portion of honest generation through
eta. The child transcript and mask root can be computed by a selector. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDrawProgram
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirForkVerifier (Wire stage inst)
open WhirAuxFork (Parent child)
open WhirAuxWire (multFrame crossFrame)
open WhirAuxBatch (linTag foldTag betaTag)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (suffix)
open WhirForkExecution (Check next scalar)
open WhirMultiplicity (Lookup circuit publicData)
open WhirHonestWire (wire)
open WhirGoldFour (K)
open WhirHonestDraws (Samples)
open WhirHonestGateHistory (Succeeds scalar_ok gate)
open WhirHonestInitial (maskClaim)
open WhirHonestSource (mask)
open WhirHonestBase (maskRoot)
open WhirHonestPrefix (follow)
open WhirGroundQueries (answer)
noncomputable section

structure Job (n m k : ℕ) where
  ctx : Digest
  spec : Parent → Lookup n m k
  p : Parent
  a : Memory
  b : Memory
  d : Memory
  seed : Wire k
  v : ℕ → K
  first : Input
  root : Digest

variable {n m k : ℕ} [NeZero k] (pr : Digest) (fuel : ℕ) (j : Job n m k)

def program : Check (Input × K) :=
  let l := j.spec j.p
  let pub := publicData j.ctx j.spec
  next (scalar pr fuel linTag (j.first ++ multFrame l.claims)) fun lin =>
  next (WhirHonestGate.generate pr fuel (circuit l) j.a lin.2 lin.1) fun checked =>
  next (scalar pr fuel foldTag checked.1) fun fold =>
  let t := checked.2
  let f := wire l j.a j.b j.d lin.2 t.rs t.rho t.zs fold.2 j.seed
  next (scalar pr fuel betaTag (fold.1 ++ crossFrame f.cross)) fun beta =>
  let data := stage pub j.p f t lin.2 fold.2
  let fixed := { j.seed with root := j.root, mask := maskClaim j.v data beta.2 }
  let out := wire l j.a j.b j.d lin.2 t.rs t.rho t.zs fold.2 fixed
  scalar pr fuel etaTag (beta.1 ++ suffix (inst pub j.p out data beta.2))

variable (w : World)

theorem succeeds (log : List Observation) (pos : 0 < fuel)
    (ok : WhirHonestDrawSearch.Safe pr fuel w log) :
    Succeeds w log (program pr fuel j) := by
  unfold program
  exact WhirHonestGateHistory.seq w log (scalar_ok w log pr fuel pos ok _ _) fun _ _ =>
    WhirHonestGateHistory.seq w log (gate w log pr fuel pos ok _ _ _ _) fun _ _ =>
    WhirHonestGateHistory.seq w log (scalar_ok w log pr fuel pos ok _ _) fun _ _ =>
    WhirHonestGateHistory.seq w log (scalar_ok w log pr fuel pos ok _ _) fun _ _ =>
      scalar_ok w log pr fuel pos ok _ _

variable (ctx : Digest) (spec : Parent → Lookup n m k) (p : Parent)
    (a b d : Memory) (seed : Wire k) (omega : K) (v : ℕ → K)

def actual : Job n m k :=
  ⟨ctx,spec,p,a,b,d,seed,v,(child pr p w).input,maskRoot w ctx (mask omega v)⟩

theorem exact_samples :
    answer (program pr fuel (actual pr w ctx spec p a b d seed omega v)) w ≠ none ↔
      Samples pr ctx spec p a b d seed fuel w omega v := by
  simp only [program,actual,follow,Samples]
  simp only [ne_eq,WhirGateFailure.exhausted]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestDrawProgram
