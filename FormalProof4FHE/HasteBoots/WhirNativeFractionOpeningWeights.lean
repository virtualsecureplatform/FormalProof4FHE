module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionShortWeight

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionOpeningWeights

open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirGateLoop (Batch)
open WhirGateLayout (book)
open WhirForkVerifier (Wire stage)
open WhirAuxFork (Parent)
open WhirMultiplicity (Lookup publicData circuit vector)
open WhirHonestBatch (endData batch)
open WhirHonestMatrix (diagonal)
open WhirStageWeights (weights)
open WhirInstanceFrame (weighted)
open WhirBatchBridge (Data)
noncomputable section

variable {n m : ℕ}

theorem matrix (ctx : Digest) (spec : Parent → Lookup n m 11) (p : Parent)
    (f : Wire 11) (s b e : Memory) (t : Batch 11) (lin root : K)
    (ok : t = batch (circuit (spec p)) s lin t.rs t.rho t.zs) :
    let l := spec p
    let d := stage (publicData ctx spec) p f t lin root
    d.weights = weights (book (circuit l)) (endData (circuit l) s lin t.rs t.rho t.zs)
      (diagonal b e (vector l.br 1) (vector l.ks 2)) lin root := by
  intro l d
  unfold d
  conv => lhs; rw [ok]
  rfl

theorem weightedMatrix (ctx : Digest) (spec : Parent → Lookup n m 11) (p : Parent)
    (f : Wire 11) (s b e : Memory) (t : Batch 11) (lin root beta : K)
    (ok : t = batch (circuit (spec p)) s lin t.rs t.rho t.zs) :
    let l := spec p
    let ws := weights (book (circuit l)) (endData (circuit l) s lin t.rs t.rho t.zs)
      (diagonal b e (vector l.br 1) (vector l.ks 2)) lin root
    WhirInstanceFrame.weights (stage (publicData ctx spec) p f t lin root) beta =
      fun i => weighted (fun j => (![ws 0,vector l.br 1,vector l.ks 2,ws 3] : Fin 4 → ℕ → K) j i) beta := by
  intro l ws
  funext i
  rw [WhirInstanceFrame.weights,matrix ctx spec p f s b e t lin root ok]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionOpeningWeights
