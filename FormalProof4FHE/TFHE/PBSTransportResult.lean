module
public import FormalProof4FHE.TFHE.PBSTransportUniform
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Transport
open Triple.Dormant
variable {n : ℕ} (t : Twiddles) (i j : Bool) (rows : RowLaws stock)
    (P : Batch n → Prop) (v : Batch n → Vector)

def blind (d : ℕ) (w : Batch n) := P w ∧ adverse t i j d w (v w)

theorem adjusted (d : ℕ) (k : ℝ) (hk : 0 ≤ k) :
    (stockLaw rows n).real (Set.ofPred (blind t i j P v d)) ≤
      k * Dense.bill d + extra (stockLaw rows n) P v observe k := by
  refine (Transport.compare (stockLaw rows n) P v observe (blind t i j P v d) (adverse t i j d)
    (fun _ h => h.1) (fun _ _ _ h he => observe_eq t i j d _ _ _ _ he h.2) k hk).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left (Finset.expect_le Finset.univ_nonempty
    fun u _ => reference t i j d rows n u) hk) _

/-- Any single adaptive request, without a condition on the prefix
or algebraic rank. No distribution is postulated for its angles. -/
theorem moment (d : ℕ) (k : ℝ) (hk : 0 < k) :
    (stockLaw rows n).real (Set.ofPred (blind t i j P v d)) ≤
      k * Dense.bill d + collision (stockLaw rows n) P v observe / (4*k) :=
  (adjusted t i j rows P v d k hk.le).trans (add_le_add_right (extra_bound _ _ _ _ _ hk) _)

theorem powered {d b a : ℕ} (hb : Dense.bill d ≤ 1/2^b)
    (h : collision (stockLaw rows n) P v observe * 2^(2*a) ≤ 2^b) :
    (stockLaw rows n).real (Set.ofPred (blind t i j P v d)) ≤ 1/2^a := by
  let K : ℝ := 2^b/(2*2^a)
  refine (moment t i j rows P v d K (by unfold K;positivity)).trans ?_
  refine (add_le_add_left (mul_le_mul_of_nonneg_left hb (by unfold K;positivity : 0 ≤ K)) _).trans ?_
  unfold K
  rw [mul_comm 2 a,pow_mul] at h
  field_simp
  linarith only [h]

end Circuit.Transport
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
