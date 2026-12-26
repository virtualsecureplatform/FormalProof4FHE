module
public import FormalProof4FHE.TFHE.PBSCascadeGeometric
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cascade
open Double Triple.Dormant Fiber Priority
open Margin (Quote usage)
open AngleCount (discount)
set_option exponentiation.threshold 8192
variable {n d k l m g a z : ℕ} {b c v : ℚ} (Q : Quote d)
variable (bits : Fin (n+1) → Bool) (laws : RowLaws stock) (t : Twiddles)

def small (k : ℕ) (v : ℚ) := v * Priority.stretch (2^5516 * (3/4)^(2758-k) * (673/1000/2^22))
def squarePrice (k m : ℕ) (v : ℚ) := 3 * small k v * Priority.lastSq k m

def constantFee (k l m : ℕ) (v c : ℚ) : ℚ :=
  1/2^896 + (1/2^630 + m * (1/2^79) +
    (c + (1/2^80 + discount * (209/28 * (2^40 * (181/209)^(5516-(l-1))))) + small (k-1) v))

def enough (a k l m : ℕ) (v c b : ℚ) : Bool :=
  let x := b - constantFee k l m v c
  decide (admissible a l v = true ∧ k ≤ 2662 ∧ l ≤ 5517 ∧ 0 ≤ x ∧ squarePrice k m v ≤ x^2)

theorem small_cast (k : ℕ) (v : ℚ) : (small k v:ℝ) = reserve k v := by
  unfold small reserve Priority.stretch Priority.expense Bundle.price Bundle.discount Priority.width
  push_cast
  rfl

theorem constant_cast (k l m : ℕ) (v c : ℚ) :
    (constantFee k l m v c:ℝ) = 1/2^896 +
      (Precise.initial m + (c + AngleCount.reserve l + reserve (k-1) v)) := by
  unfold constantFee Precise.initial AngleCount.reserve Leaf.balance Parity.charge Folded.price
  push_cast
  rw [small_cast]

theorem square_cast (k m : ℕ) (hv : 0 ≤ v) : (squarePrice k m v:ℝ) = geometric k v m ^ 2 := by
  rw [geometric,mul_pow,multiplier,Real.sq_sqrt (mul_nonneg (by norm_num) (reserve_nn _ _ hv))]
  unfold squarePrice
  push_cast
  rw [small_cast,Priority.last_cast]

theorem numeric (h : enough a k l m v c b) (hg : g ≤ m) :
    1/2^896 + (Precise.initial g +
      (c + AngleCount.reserve l + reserve (k-1) v + geometric k v g)) ≤ (b:ℝ) := by
  obtain ⟨hv,_,_,ha,hb⟩ := of_decide_eq_true h
  have hn : 0 ≤ v := zero_le_one.trans (of_decide_eq_true hv).2.2.1
  have hd := Rat.cast_le (K := ℝ) |>.mpr hb
  rw [square_cast _ _ hn,Rat.cast_pow] at hd
  have he := le_of_sq_le_sq hd (Rat.cast_nonneg.mpr ha)
  rw [Rat.cast_sub] at he
  have hm : Precise.initial g ≤ Precise.initial m := add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) (by positivity))
  rw [← add_assoc (Precise.initial g) _ (geometric k v g),← add_assoc _ _ (geometric k v g),
    ← constant_cast]
  refine le_trans (add_le_add ?_ (growth k v hg)) (le_sub_iff_add_le'.mp he)
  rw [constant_cast,constant_cast]
  exact add_le_add le_rfl (add_le_add hm le_rfl)
end Circuit.Cascade
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
