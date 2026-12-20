module
public import FormalProof4FHE.TFHE.PBSNarrowGeometric
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Narrow
open Double Triple.Dormant Fiber Smooth
open Double Triple.Dormant
variable {d n : ℕ} (Q : Margin.Quote d)
  (bits : Fin (n+1) → Bool) (t : Twiddles) (rows : RowLaws stock) (os : List Op)
local notation "P" => stockLaw rows (n+1)
local notation "F" => Measure.real (stockLaw rows (n+1)) (Set.ofPred (Tilt.failure bits t d os))
local notation "D" => Cone.distinct n os

/-- Use all the space left in the two-neighbor inequality. -/
def exponent (m : ℕ) := (2638-m)/4
def offset (m : ℕ) := (2638-m)%4

def each (m : ℕ) : ℚ :=
  Charge.rate Q + ((8-offset m : ℕ) : ℚ)*(1/2^(exponent m))

def cost (m : ℕ) := m * each Q m

theorem pos (m : ℕ) : 0 ≤ each Q m :=
  add_nonneg (Charge.nonnegative Q) (by positivity)

theorem length_cost (hd : 55 ≤ d) {m : ℕ} (hs : os.length ≤ m) (hm : m ≤ 2534) :
    F ≤ (cost Q m:ℝ) := by
  have hi : offset m < 4 := Nat.mod_lt _ (by decide)
  have he : os.length + offset m + 4*exponent m ≤ 2638 := by
    unfold offset exponent
    omega
  have hc := geometric bits t d rows os (Charge.quote Q hd) hi
    (by unfold exponent;omega) he
  rw [cost,Rat.cast_mul,Rat.cast_natCast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs)
    (Rat.cast_nonneg.mpr (pos Q m)))
  rw [each,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_div,Rat.cast_one,
    Rat.cast_pow,Rat.cast_ofNat]
  exact hc

theorem distinct (hd : 55 ≤ d) {m : ℕ} (hs : (D).length ≤ m) (hm : m ≤ 2534) :
    F ≤ (cost Q m:ℝ) :=
  (measureReal_mono (Profile.compact bits t (by omega : 42 ≤ d) os)).trans
    (length_cost Q bits t rows _ hd hs hm)

theorem per (hd : 55 ≤ d) {m : ℕ} (hs : (D).length ≤ m) (hm : m ≤ 2534)
    (hb : each Q m ≤ 1/2^40) : F ≤ (D).length * (1/2^40) := by
  have hr := Rat.cast_le (K := ℝ) |>.mpr hb
  rw [each,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,Rat.cast_div,Rat.cast_one,Rat.cast_pow,
    Rat.cast_ofNat,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] at hr
  exact (all bits t d rows os (Charge.quote Q hd)
    (show offset m < 4 from Nat.mod_lt _ (by decide))
    (show 26 ≤ exponent m from by unfold exponent;omega)
    (by unfold exponent offset;omega)).trans
    (mul_le_mul_of_nonneg_left hr (by positivity))
end Circuit.Narrow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
