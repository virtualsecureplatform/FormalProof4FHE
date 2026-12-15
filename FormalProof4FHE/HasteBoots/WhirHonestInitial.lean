module
public import FormalProof4FHE.HasteBoots.WhirHonestSource

@[expose] public section
/-! The matrix opening fixes the weighted sum of the four rows.
Compute the mask claim separately, before mixing with eta. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestInitial
open WhirGoldFour (K)
open WhirAuxLinear (combine)
open WhirGroupSlots (Row)
open WhirMultiProof (extValue Quartic)
open WhirSharedPath (Instance initialState)
open WhirBatchBridge (Data)
open WhirSharedSumcheck (dot)
open WhirHonestSource (Rows lifted)
open WhirInstanceFrame (Claims weights weighted_eq sigma snoc)
open WhirAuxBatch (Opened opened_checked)
open WhirEtaBase (matrix)
open WhirOodBinding (put)
open WhirClaimWords (encode decoded)
open Finset
noncomputable section

variable (a : Rows) (m : ℕ → K) (data : Data) (beta eta : K)

def sources : Fin 5 → ℕ → K := Fin.snoc (fun r => lifted (a r)) m

def mixed (j : ℕ) := combine (fun r => sources a m r j) eta

def maskClaim : Quartic := encode (dot (2^15) m (weights data beta)) (fun _ => false)

theorem row (opened : Opened (matrix 15 a data.weights data.sent) beta) (r : Row) :
    dot (2^15) (lifted (a r)) (weights data beta) = combine (data.sent r) beta := by
  refine Eq.trans ?_ (opened_checked opened r)
  unfold dot
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [matrix,weights,weighted_eq,combine,lifted,Algebra.smul_def,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem linear (n : ℕ) (f : Fin 5 → ℕ → K) (v : ℕ → K) :
    dot n (fun j => combine (fun r => f r j) eta) v =
      combine (fun r => dot n (f r) v) eta := by
  simp only [dot,combine,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem initial (inst : Instance) (opened : Opened (matrix 15 a data.weights data.sent) beta)
    (claims : Claims data beta inst.claims) (mask : inst.maskClaim = maskClaim m data beta) :
    (put (initialState inst data beta eta) (mixed a m eta)).Correct := by
  change dot (2^15) (mixed a m eta) (weights data beta) = sigma inst.claims inst.maskClaim eta
  have eq : (fun r => dot (2^15) (sources a m r) (weights data beta)) =
      Fin.snoc (fun r => extValue (inst.claims r)) (extValue inst.maskClaim) := by
    funext r
    refine Fin.lastCases ?_ (fun i => ?_) r
    · simp only [sources,Fin.snoc_last,mask,maskClaim,decoded]
    · simp only [sources,Fin.snoc_castSucc]
      rw [claims i,weighted_eq]
      exact row a data beta opened i
  exact (linear eta _ (sources a m) _).trans (by rw [eq,snoc]; rfl)

end
end FormalProof4FHE.HasteBoots.WhirHonestInitial
