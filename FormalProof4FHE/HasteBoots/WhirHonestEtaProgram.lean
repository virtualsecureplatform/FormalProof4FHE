module
public import FormalProof4FHE.HasteBoots.WhirHonestPrepareCost

@[expose] public section
/-! Expose the mask root as a program input. Instantiating it with
the computed digest gives the very same through-eta verifier program. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestEtaProgram
open WhirHonestMasked (count)
open WhirHonestStageRisk (seqCost scalarCost)
open NativeBabyBearLookupLogBudget (Entries)
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirForkVerifier (Wire Output beginChild stage inst)
open WhirAuxFork (Parent)
open WhirAuxWire (multFrame crossFrame)
open WhirAuxBatch (linTag foldTag betaTag)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (suffix)
open WhirForkExecution (Check next scalar)
open WhirMultiplicity (Lookup circuit publicData)
open WhirHonestWire (wire)
open WhirGoldFour (K)
open WhirHonestInitial (maskClaim)
open WhirHonestSource (mask)
open WhirHonestBase (maskRoot)
noncomputable section

variable {n m k : ℕ} [NeZero k] (pr ctx : Digest) (spec : Parent → Lookup n m k)
    (p : Parent) (a b d : Memory) (seed : Wire k) (fuel : ℕ)
    (v : ℕ → K) (digest : Digest)

def update (data : WhirBatchBridge.Data) (beta : K) : Wire k :=
  { seed with
    root := digest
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
  let fixed := update seed v digest data beta.2
  let out := wire l a b d lin.2 t.rs t.rho t.zs fold.2 fixed
  next (WhirProofProgram.prepare out.groups (WhirForkCache.commits ctx p)
    out.proof.firstPath.paths.length) fun table =>
  let pe := beta.1 ++ suffix (inst pub p out data beta.2)
  next (scalar pr fuel etaTag pe) fun eta =>
    .pure (some (out,⟨t,lin.2,fold.2,beta.2,eta.2,pe,eta.1,table⟩))

theorem original (w : World) (omega : K) :
    generate pr ctx spec p a b d seed fuel v (maskRoot w ctx (mask omega v)) =
      WhirHonestMasked.generate pr ctx spec p a b d seed fuel w omega v := rfl

def cost (fuel k : ℕ) := 7 + WhirHonestDrawCost.budget fuel k + 4

theorem bounded (w : World) :
    Entries (generate pr ctx spec p a b d seed fuel v digest) w (cost fuel k) := by
  let f := fuel + 3
  rw [show cost fuel k = 7 + (f + ((2*k+1)*f + (f + (f + (4 + (f + 0)))))) by
    unfold cost f WhirHonestDrawCost.budget
    ring]
  unfold generate
  apply seqCost w (WhirHonestPrepareCost.child w pr p)
  intro
  apply seqCost w (scalarCost _ _ _ _ _)
  intro
  apply seqCost w (WhirHonestDrawCost.gate _ _ _ _ _ _ _)
  intro
  apply seqCost w (scalarCost _ _ _ _ _)
  intro
  apply seqCost w (scalarCost _ _ _ _ _)
  intro
  apply seqCost w (WhirHonestPrepareCost.bound _ _ _ _)
  intro
  exact seqCost w (scalarCost _ _ _ _ _) fun _ => Entries.pure _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestEtaProgram
