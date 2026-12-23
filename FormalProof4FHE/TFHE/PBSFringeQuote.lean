module
public import FormalProof4FHE.TFHE.PBSFringeGeometric
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fringe
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {d n : ℕ} (Q : Margin.Quote d)
  (bits : Fin (n+1) → Bool) (t : Twiddles) (rows : RowLaws stock) (os : List Op)
local notation "P" => stockLaw rows (n+1)
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))
local notation "D" => Cone.distinct n os

def exponent (m : ℕ) := (2652-m)/3
def offset (m : ℕ) := (2652-m)%3

def surcharge (m : ℕ) : ℚ :=
  ((6-offset m : ℕ) : ℚ)*(1/2^(exponent m))

def each (m : ℕ) : ℚ :=
  Charge.rate Q + 68 * surcharge m / (max m 68 : ℕ)

def cost (m : ℕ) := m * each Q m

theorem fee_nonneg (m : ℕ) : 0 ≤ surcharge m := by
  unfold surcharge
  positivity

theorem pos (m : ℕ) : 0 ≤ each Q m :=
  add_nonneg (Charge.nonnegative Q)
    (div_nonneg (mul_nonneg (by norm_num) (fee_nonneg m)) (by positivity))

theorem amount (m : ℕ) :
    cost Q m = m * Charge.rate Q + (min m 68 : ℕ) * surcharge m := by
  rw [cost,each,mul_add]
  by_cases h : m ≤ 68
  · rw [min_eq_left h,max_eq_right h]
    push_cast
    ring
  have hm : (0:ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [min_eq_right (by omega),max_eq_left (by omega)]
  push_cast
  field_simp

theorem length_cost (hd : 55 ≤ d) {m : ℕ} (hs : os.length ≤ m) (hm : m ≤ 2547) :
    F ≤ (cost Q m:ℝ) := by
  have hi : offset m < 3 := Nat.mod_lt _ (by decide)
  have he : os.length + offset m + 3*exponent m ≤ 2652 := by
    unfold offset exponent
    omega
  have hc := geometric bits t d rows os (Charge.quote Q hd) hi
    (by unfold exponent;omega) he (min_le_min_right 68 hs)
  rw [amount,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,Rat.cast_natCast,Rat.cast_natCast]
  refine hc.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs)
    (Rat.cast_nonneg.mpr (Charge.nonnegative Q))) ?_)
  simp only [surcharge,Rooted.extra,Rat.cast_mul,Rat.cast_natCast,Rat.cast_div,
    Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
  exact le_rfl

theorem distinct (hd : 55 ≤ d) {m : ℕ} (hs : (D).length ≤ m) (hm : m ≤ 2547) :
    F ≤ (cost Q m:ℝ) :=
  (measureReal_mono (Profile.compact bits t (by omega : 42 ≤ d) os)).trans
    (length_cost Q bits t rows _ hd hs hm)
end Circuit.Fringe
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
