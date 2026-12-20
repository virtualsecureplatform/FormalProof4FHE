module
public import FormalProof4FHE.TFHE.PBSEstimateShape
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

variable {m u k K e g h b r : ℕ}

theorem amortized (hd : 55 ≤ d) (hs : (D).length ≤ m) (hm : m ≤ 2471)
    (hx : each Q m ≤ 1/2^u) :
    F ≤ (D).length * (1/2^u) := by
  have hi : offset m < 4 := Nat.mod_lt _ (by decide)
  have he : (D).length + offset m + 4*exponent m ≤ 2471 := by
    unfold offset exponent;omega
  have hh := Rooted.distinctWith bits t d rows os (Charge.quote Q hd) DoubleView.plan hi he
  have hq := (Rat.cast_le (K := ℝ)).mpr hx
  unfold each at hq
  push_cast at hq
  exact hh.trans (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _))

theorem joint (hd : 55 ≤ d) (hs : (D).length ≤ m) (hm : m ≤ 2471)
    (hx : cost Q m ≤ 1/2^u) : F ≤ 1/2^u := by
  have hq := (Rat.cast_le (K := ℝ)).mpr hx
  push_cast at hq
  exact (distinct Q bits t rows os hd hs hm).trans hq

theorem shallow (hd : 55 ≤ d) (hc : Balanced.fits g k K e h b r)
    (hn : ∀ i, Layer.depth os i ≤ 12) (hg : 4095 ≤ g ∧ g ≤ 4130) (hx : tree Q K e ≤ 1/2^u) :
    F ≤ (D).length * (1/2^u) := by
  have hh := compact Q bits t rows os hd hc (Balanced.shallow os n hn hg.1) hg.2
  have hq := (Rat.cast_le (K := ℝ)).mpr hx
  push_cast at hq
  exact hh.trans (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _))

theorem by_slice (hd : 55 ≤ d) (hc : Rooted.fits n g os) (hg : g ≤ 2471)
    (hx : slice Q g ≤ 1/2^u) :
    F ≤ os.length * (1/2^u) := by
  have hq := (Rat.cast_le (K := ℝ)).mpr hx
  push_cast at hq
  exact (slices Q bits t rows os hd hc hg).trans (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _))
end Circuit.Estimate
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
