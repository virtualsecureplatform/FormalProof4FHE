module
public import FormalProof4FHE.TFHE.PBSOpeningTable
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

def weight (k h : ℕ) : ℝ := (3/4)^(h-k)

theorem pos (h : ℕ) : 0 ≤ weight k h := by unfold weight; positivity

theorem decreases : Antitone (weight k) :=
  fun _ _ he => pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_right he k)

theorem list_price {h m : ℕ} (hm : h ≤ m) (hh : h ≤ 2662) :
    weight k h * Bundle.price h ≤ Bundle.price (min k m) := by
  have hs : weight k h * ((3/4:ℝ)^(2758-h)) ≤ (3/4:ℝ)^(2758-min k m) := by
    rw [weight,←pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  unfold Bundle.price Priority.width
  rw [←mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity))
    (by unfold Bundle.discount;positivity)

theorem price_mono (b : Bool) {x y : ℝ} (h : x ≤ y) :
    Priority.rate s t r b x R ≤ Priority.rate s t r b y R := by
  apply Real.sqrt_le_sqrt
  unfold Priority.energy
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h ?_) (CellShift.norm_nonneg _))
    (by norm_num)
  unfold CellShift.volume
  positivity

theorem normalize (o : Op) {h m : ℕ} (hm : h ≤ m) (hh : h ≤ 2662) :
    Real.sqrt (weight k h) * Priority.rate s t r (Priority.reuse o) (Bundle.price h) R ≤
      Cascade.fee k s t r R m o := by
  rw [← Cascade.rescale _ _ _ _ _ _ _ (pos _ _)]
  exact price_mono s t r R _ (list_price k hm hh)
end Circuit.Taper
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
