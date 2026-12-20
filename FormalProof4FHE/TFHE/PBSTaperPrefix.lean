module
public import FormalProof4FHE.TFHE.PBSTaperLower
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Taper
open Double Triple.Dormant Fiber Priority
variable (a k : ℕ) (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (r : RowWords)
    (R : RingTape)
open Cascade (route stall)
local notation "C" => fun W => prior s t input (R,W,r)
open Cascade (duration low)
variable (os : List Op) (w : Sample)

def startCost (os : List Op) (w : Sample) :=
  flag (low 2662 s t input os w) * weight k (height (prior s t input w os))

def amount (a l : ℕ) : ℝ := (l-2662-a:ℕ) * ((l-2662-a:ℕ)-1:ℝ)

theorem amount_pos {l : ℕ} (h : 2662+a+2 ≤ l) : 0 < amount a l := by
  have hh : (1:ℝ) < (l-2662-a:ℕ) := by exact_mod_cast (show 1 < l-2662-a by omega)
  exact mul_pos (zero_lt_one.trans hh) (sub_pos.mpr hh)

theorem track (ha : 1 ≤ a) (hl : 2662+a+2 ≤ os.length) :
    startCost k s t input os w * amount a os.length ≤ pairs a k (prior s t input w os) := by
  rw [startCost,mul_comm (flag _),mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (Cascade.detects a 2662 s t input w ha os hl) (pos _ _)).trans (floor_pair _ _ _)

def setupCost (a k l : ℕ) :=
  duration k l ^ 2 * expense (Bundle.price k) / amount a l

theorem opening (ha : 1 ≤ a) (hk : k ≤ 2758) (hl : 2662+a+2 ≤ os.length)
    (hs : route a os) :
    (𝔼 R, 𝔼 W, startCost k s t input os (R,W,r)) ≤ setupCost a k os.length := by
  rw [setupCost,le_div_iff₀ (amount_pos a hl)]
  refine le_trans ?_ (second a k s t input r hk os hs)
  simp only [Finset.expect_mul]
  exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
    track _ _ _ _ _ _ _ ha hl
end Circuit.Taper
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
