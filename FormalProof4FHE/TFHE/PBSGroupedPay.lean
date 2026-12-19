module
public import FormalProof4FHE.TFHE.PBSGroupedQuota
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
set_option exponentiation.threshold 4096

def units (g : ℕ) := g + 54*(g-940)
def extra (g d i : ℕ) := (g+d+22*i)-1138
def amount (g i : ℕ) : ℝ := units g * (2^(569-11*i)/2^637)

theorem repriced {g d i : ℕ} (hg : g ≤ 960) (hd : d + 22*i ≤ 198) (hp : 0 < d) (hn : 0 < g) :
    units (g-d) + 2^((extra g d i+1)/2) ≤ units g := by
  let r := extra g d i
  have hr : r ≤ 20 := by unfold r extra; omega
  have hx : 2^((r+1)/2) ≤ 1 + 54*r := by interval_cases r <;> decide
  have he : (g-d-940)+r ≤ g-940 := by unfold r extra;omega
  change units (g-d) + 2^((r+1)/2) ≤ units g
  unfold units
  omega

theorem pay {g d i : ℕ} (hg : g ≤ 960) (hd : d + 22*i ≤ 198) (hp : 0 < d) (hn : 0 < g) :
    amount (g-d) i + 2^(569-11*i+(extra g d i+1)/2)/2^637 ≤ amount g i := by
  have hx := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr (repriced hg hd hp hn)) (by positivity : (0:ℝ) ≤ 2^(569-11*i)/2^637)
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_mul] at hx
  unfold amount
  rw [pow_add,mul_comm ((2:ℝ)^(569-11*i)),mul_div_assoc]
  exact hx

theorem moved {g i : ℕ} (hi : i ≤ 8) :
    2048*amount g (i+1) = amount g i := by
  unfold amount
  rw [show 569-11*i = 569-11*(i+1)+11 by omega,pow_add]
  ring
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
