module
public import FormalProof4FHE.HasteBoots.WhirHonestMatrix

@[expose] public section
/-! The honest cross terms can use the already registered multiplicity
words unchanged. This keeps their frame independent of later challenges. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWire
open WhirGoldFour (K)
open WhirOtp (Memory)
open WhirGateCubic (Vec)
open WhirMultiplicity (Registration Lookup circuit vector equation publicData)
open WhirDeltaGroups (Separated)
open WhirHonestMatrix (dot base)
open WhirHonestBatch (batch)
open WhirForkVerifier (Wire stage)
open WhirAuxFork (Parent)
open WhirMultiProof (extValue)
open WhirPbsWord (memory)
open Finset
noncomputable section

theorem diagonal (reg : Registration) (j : Fin 4) (a g b : Memory) (x : K)
    (sep : Separated reg j a b) (ok : (equation reg x).value a g = 0) :
    dot b (vector reg j) = x := by
  have balance : WhirMultiplicity.Balanced reg j a b := by
    unfold WhirMultiplicity.Balanced
    rw [show WhirOtp.pad b (WhirStageWeights.blind j) + WhirOtp.pad b reg.length -
      WhirOtp.pad a (reg.off+reg.length) = 0 from sep.1,zero_add]
    simp only [sep.2,WhirDeltaGroups.regroup]
  rw [WhirMultiplicity.Balanced,← WhirMultiplicity.weighted] at balance
  rw [WhirMultiplicity.emitted] at ok
  rw [dot,Fin.sum_univ_eq_sum_range (fun i => b i • vector reg j i),WhirMultiplicity.opening]
  linear_combination balance + ok

variable {n m k : ℕ} [NeZero k] (l : Lookup n m k) (a b d : Memory)
    (lin : K) (r : Vec k) (rho : K) (z : Vec k) (fold : K)

def other := WhirHonestMatrix.data (circuit l) a b d (vector l.br 1) (vector l.ks 2) lin r rho z fold

def wire (w : Wire k) : Wire k :=
  let t := batch (circuit l) a lin r rho z
  { w with
    mult := l.claims
    gates := ⟨t.y,t.polys,t.sent⟩
    cross := fun i => WhirClaimWords.encode ((other l a b d lin r rho z fold).cross i) (fun _ => false) }

theorem linked (w : Wire k) (ok : WhirRadixRows.Valid (circuit l) a (memory (circuit l) a))
    (br : Separated l.br 1 a b) (ks : Separated l.ks 2 a d) :
    let p := wire l a b d lin r rho z fold w
    WhirStageWeights.Other.mk (vector l.br 1) (vector l.ks 2)
      (extValue (p.mult 0)) (extValue (p.mult 1)) (fun i => extValue (p.cross i)) =
      other l a b d lin r rho z fold := by
  have h := ok.1 l.brIndex
  have t := ok.1 l.ksIndex
  change (WhirMultiplicity.equations l _).value _ _ = 0 at h t
  rw [WhirMultiplicity.equations,ite_eq_left rfl] at h
  rw [WhirMultiplicity.equations,ite_eq_right l.distinct.symm,ite_eq_left rfl] at t
  dsimp only [wire]
  rw [← diagonal _ _ _ _ _ _ br h,← diagonal _ _ _ _ _ _ ks t]
  simp only [WhirClaimWords.decoded]
  dsimp only [other,WhirHonestMatrix.data,WhirHonestMatrix.diagonal]

theorem opened (ctx : NativeRootMessage.Digest) (spec : Parent → Lookup n m k) (p : Parent)
    (w : Wire k) (beta : K) (nz : rho ≠ 0)
    (ok : WhirRadixRows.Valid (circuit (spec p)) a (memory (circuit (spec p)) a))
    (br : Separated (spec p).br 1 a b) (ks : Separated (spec p).ks 2 a d) :
    let l := spec p
    let f := wire l a b d lin r rho z fold w
    let t := stage (publicData ctx spec) p f (batch (circuit l) a lin r rho z) lin fold
    WhirAuxBatch.Opened (WhirEtaBase.matrix 15 (base (circuit l) a b d) t.weights t.sent) beta := by
  dsimp only [stage,publicData]
  have eq := linked (spec p) a b d lin r rho z fold w ok br ks
  dsimp only at eq
  rw [eq]
  exact WhirHonestMatrix.opened_all _ _ _ _ _ _ _ _ _ _ _ ok nz beta

end
end FormalProof4FHE.HasteBoots.WhirHonestWire
