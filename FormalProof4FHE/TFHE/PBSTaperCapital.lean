module
public import FormalProof4FHE.TFHE.PBSTaperPrefix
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
open Cascade (shrink)
variable {b : ℝ} (hb : 0 < b) (hu : b ≤ 1)

/-- Full weight below the cutoff, a decreasing weight above it.
The parameter b ranges from zero to one over the continuation. -/
def cap (k : ℕ) (b : ℝ) (h : ℕ) :=
  if h ≤ k then 1 else (1-b) * (3/4) * shrink (k+1) h

def rest (k : ℕ) := 3/4 * shrink (k+1) 2662

theorem rest_nn : 0 ≤ rest k := by unfold rest shrink; positivity

include hu in
theorem cap_nn (h : ℕ) : 0 ≤ cap k b h := by
  have h' := sub_nonneg.mpr hu
  unfold cap shrink
  split <;> positivity

include hb hu in
theorem cap_le (h : ℕ) : cap k b h ≤ 1 := by
  unfold cap shrink
  split
  · exact le_rfl
  refine le_trans (mul_le_mul_of_nonneg_left
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num))
    (mul_nonneg (sub_nonneg.mpr hu) (by norm_num))) ?_
  linarith only [hb]

include hb hu in
theorem cap_mono : Antitone (cap k b) := by
  intro i j hij
  by_cases hi : i ≤ k
  · exact (cap_le _ hb hu _).trans_eq (show cap k b i = 1 by rw [cap,ite_eq_left hi]).symm
  rw [cap,cap,ite_eq_right hi,ite_eq_right (show ¬j ≤ k by omega)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sub_nonneg.mpr hu) (by norm_num))
  unfold shrink
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

include hb in
theorem early {h : ℕ} (hh : h ≤ 2662) : cap k b h ≤ weight k h := by
  by_cases he : h ≤ k
  · rw [cap,ite_eq_left he,weight,Nat.sub_eq_zero_of_le he,pow_zero]
  rw [cap,ite_eq_right he,shrink,min_eq_left hh,weight,
    show h-k = h-(k+1)+1 by omega,pow_succ']
  exact mul_le_mul (by linarith only [hb])
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by norm_num)
end Circuit.Taper
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
