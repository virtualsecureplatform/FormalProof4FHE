module
public import FormalProof4FHE.TFHE.PBSProfilePooled
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Profile
open Triple.Dormant Coupled
set_option exponentiation.threshold 1024
variable {n d : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (rows : RowLaws stock)
    (os : List Op)

def start (m : ℕ) : ℝ := 1/2^44 + 1/2^630 + m * (1/2^79)
def room (m : ℕ) : ℝ := m * (1/2^41) - start m

theorem reduction (hd : 42 ≤ d) (he : d ≤ 256) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      start os.length + (stockLaw rows (n+1)).real (Set.ofPred (report bits t d os)) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add_left (Radius.base_bound rows os) _))
  exact fun v h => or_iff_not_imp_left.mpr (witness bits t hd he os v (missed bits t hd os v h))

theorem joint (hd : 42 ≤ d) (he : d ≤ 256) {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      start os.length + os.length * (k * Address.bill d + l * Dense.bill d) +
        loss bits t rows os k l := by
  refine (reduction bits t rows os hd he).trans
    ((add_le_add_right (weighted (d := d) bits t rows os hk hl) _).trans_eq ?_)
  ring

theorem sufficient (hd : 42 ≤ d) (he : d ≤ 256) {k l : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l)
    (ha : k * Address.bill d ≤ 1/2^42) (hb : l * Dense.bill d ≤ 1/2^42)
    (hx : loss bits t rows os k l ≤ room os.length) :
    (stockLaw rows (n+1)).real (Set.ofPred (Tilt.failure bits t d os)) ≤
      os.length * (1/2^40) := by
  refine (joint bits t rows os hd he hk hl).trans ?_
  refine (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add ha hb)
    (Nat.cast_nonneg (α := ℝ) os.length)) _) hx).trans_eq ?_
  unfold room
  ring

theorem room_le (m : ℕ) (hm : 0 < m) : (m:ℝ)*(447/2^50) ≤ room m := by
  have hh : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold room start
  linarith only [hh]
end Circuit.Profile
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
