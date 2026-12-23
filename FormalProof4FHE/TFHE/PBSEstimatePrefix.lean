module
public import FormalProof4FHE.TFHE.PBSBalancedTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Estimate
open Double Triple.Dormant
variable {d n : ℕ} (Q : Margin.Quote d)
  (bits : Fin (n+1) → Bool) (t : Twiddles) (rows : RowLaws stock) (os : List Op)
local notation "P" => stockLaw rows (n+1)
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))
local notation "D" => Cone.distinct n os

/-- Use all the space left in the two-neighbor inequality. -/
def exponent (m : ℕ) := (2471-m)/4
def offset (m : ℕ) := (2471-m)%4

def each (m : ℕ) : ℚ :=
  Charge.rate Q + ((8-offset m : ℕ) : ℚ)*(1/2^(exponent m))

def cost (m : ℕ) := m * each Q m

theorem pos (m : ℕ) : 0 ≤ each Q m :=
  add_nonneg (Charge.nonnegative Q) (by positivity)

theorem length (hd : 55 ≤ d) {m : ℕ} (hs : os.length ≤ m) (hm : m ≤ 2471) :
    F ≤ (cost Q m:ℝ) := by
  have hi : offset m < 4 := Nat.mod_lt _ (by decide)
  have he : os.length + offset m + 4*exponent m ≤ 2471 := by
    unfold offset exponent
    omega
  have hc := Rooted.geometricWith bits t d rows os (Charge.quote Q hd) DoubleView.plan hi he
  rw [cost,Rat.cast_mul,Rat.cast_natCast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs)
    (Rat.cast_nonneg.mpr (pos Q m)))
  rw [each,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_div,Rat.cast_one,
    Rat.cast_pow,Rat.cast_ofNat]
  exact hc

theorem distinct (hd : 55 ≤ d) {m : ℕ} (hs : (D).length ≤ m) (hm : m ≤ 2471) :
    F ≤ (cost Q m:ℝ) :=
  (measureReal_mono (Profile.compact bits t (by omega : 42 ≤ d) os)).trans
    (length Q bits t rows _ hd hs hm)
end Circuit.Estimate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
