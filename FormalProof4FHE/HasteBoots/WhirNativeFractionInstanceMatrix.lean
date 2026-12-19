module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceBytes

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceMatrix
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirGateLoop (Batch result)
open WhirGateLayout (book terminal Circuit)
open WhirForkVerifier (Wire stage)
open WhirAuxFork (Parent)
open WhirMultiplicity (Lookup publicData circuit vector)
open WhirHonestBatch (endData batch)
open WhirHonestMatrix (diagonal dot)
open WhirStageWeights (weights entry)
open WhirAuxLinear (combine)
open WhirMultiProof (extValue)
open WhirPbsWord (memory)
open WhirRadixRows (Valid)
noncomputable section

variable {n m : ℕ}

theorem first (c : Circuit n m 11) (s b e : Memory) (u v : ℕ → K)
    (t : Batch 11) (lin g : K) (ok : t = batch c s lin t.rs t.rho t.zs)
    (valid : Valid c s (memory c s)) (nz : t.rho ≠ 0) :
    let w := weights (book c) (endData c s lin t.rs t.rho t.zs) (diagonal b e u v) lin g
    combine (((terminal c (result t)).bind 0 0).claim0 ((book c).bind 0 0) lin) g = dot s (w 0) := by
  intro w
  conv => lhs; rw [ok]
  have h := WhirHonestMatrix.exact c s b e u v lin t.rs t.rho t.zs g valid nz
  have eq := congrFun (congrFun h 0) 0
  dsimp only [WhirHonestMatrix.opening,WhirStageWeights.opened,WhirEtaBase.matrix,
    WhirStageWeights.sent,entry,Matrix.cons_val_zero] at eq
  rw [dite_eq_left (show (0 : Fin 4) = 0 from rfl)] at eq
  refine eq.trans ?_
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  simp only [WhirHonestMatrix.base,w,weights,Matrix.cons_val_zero]

theorem fourth (c : Circuit n m 11) (t : Batch 11) (g : K) :
    combine ((terminal c (result t)).bind 0 0).claim3 g =
      g * extValue (t.sent 2) + extValue t.y := by
  change combine ![extValue t.y,extValue (t.sent 2)] g = _
  rw [combine,Fin.sum_univ_succ,Fin.sum_univ_one]
  change g ^ (0:ℕ) * extValue t.y + g ^ (1:ℕ) * extValue (t.sent 2) = _
  rw [pow_zero,one_mul,pow_one,add_comm]

theorem sent (ctx : Digest) (spec : Parent → Lookup n m 11) (p : Parent)
    (f : Wire 11) (s b e : Memory) (t : Batch 11) (lin g : K)
    (ok : t = batch (circuit (spec p)) s lin t.rs t.rho t.zs)
    (valid : Valid (circuit (spec p)) s (memory (circuit (spec p)) s))
    (nz : t.rho ≠ 0) :
    let l := spec p
    let w := weights (book (circuit l)) (endData (circuit l) s lin t.rs t.rho t.zs)
      (diagonal b e (vector l.br 1) (vector l.ks 2)) lin g
    (stage (publicData ctx spec) p f t lin g).sent = entry
      ![dot s (w 0),extValue (f.mult 0),extValue (f.mult 1),
        g * extValue (t.sent 2) + extValue t.y] (fun i => extValue (f.cross i)) := by
  intro l w
  unfold w
  rw [← first _ s b e _ _ t lin g ok valid nz,← fourth (circuit l) t g]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceMatrix
