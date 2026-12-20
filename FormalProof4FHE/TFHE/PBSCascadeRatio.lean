module
public import FormalProof4FHE.TFHE.PBSCascadeDecay
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Cascade
open Double Triple.Dormant Fiber Priority
variable (a k : ℕ) (s : Setup stock) (t : Twiddles) (input : ℕ → Cipher) (r : RowWords)
    (R : RingTape)
local notation "C" => fun W => prior s t input (R,W,r)

/-- A uniform bound for the squared ratio between the effective
length and the number of stalls forced by low height. -/
def admissible (a l : ℕ) (v : ℚ) :=
  decide (1 ≤ a ∧ 2662+a+2 ≤ l ∧ 1 ≤ v ∧
    ((l-2662+7:ℕ):ℚ)^2 ≤ v * ((l-2662-a-1:ℕ):ℚ)^2)

theorem shift_ratio {c x y v : ℝ} (hv : 1 ≤ v) (hc : 0 ≤ c)
    (hx : 0 < x) (hy : x ≤ y) (h : (x+c)^2 ≤ v * x^2) :
    (y+c)^2 ≤ v * y^2 := by
  have h₀ := zero_le_one.trans hv
  have he : 1 ≤ Real.sqrt v := by simpa using Real.sqrt_le_sqrt hv
  have hh : x+c ≤ Real.sqrt v * x := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,Real.sq_sqrt h₀]
  have hy' : y+c ≤ Real.sqrt v * y := by
    linarith only [hh,mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr he)]
  rw [←Real.sq_sqrt h₀,←mul_pow]
  exact pow_le_pow_left₀ (add_nonneg (hx.le.trans hy) hc) hy' _

variable {l m : ℕ} {v : ℚ}

theorem ratio (hc : admissible a l v) (hk : k ≤ 2662) (hm : l ≤ m) :
    duration k m ^ 2 ≤ v * ((m-k-a:ℕ) * ((m-k-a:ℕ)-1:ℝ)) := by
  obtain ⟨_,hl,hv,hx⟩ := of_decide_eq_true hc
  have ht := Rat.cast_le (K:=ℝ) |>.mpr hx
  have hn := Rat.cast_le (K:=ℝ) |>.mpr hv
  push_cast at hn
  rw [Rat.cast_pow,Rat.cast_natCast,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] at ht
  rw [show l-2662+7 = (l-2662-a-1)+(a+8) by omega,Nat.cast_add] at ht
  have hh := shift_ratio (y := ((m-k-a-1:ℕ):ℝ)) hn (Nat.cast_nonneg _)
    (by exact_mod_cast (show 0 < l-2662-a-1 by omega)) (Nat.cast_le.mpr (by omega)) ht
  have hy : duration k m = ((m-k-a-1:ℕ):ℝ) + (a+8:ℕ) := by
    rw [duration,portion,Nat.sub_eq_zero_of_le (show k ≤ m by omega),pow_zero,
      mul_one,←Nat.cast_add,show m-k-a-1+(a+8) = m-k+7 by omega,Nat.cast_add,Nat.cast_ofNat]
  rw [hy]
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hn))
  rw [Nat.cast_sub (show 1 ≤ m-k-a by omega),Nat.cast_one,sq]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
    (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ m-k-a by omega)))

theorem probability (hc : admissible a l v) (hk : k ≤ 2662)
    (os : List Op) (hm : l ≤ os.length) (hl : route a os) :
    (𝔼 R, 𝔼 W, flag (low k s t input os (R,W,r))) ≤ v * expense (Bundle.price k) := by
  obtain ⟨ha,hh,_,_⟩ := of_decide_eq_true hc
  have hg : k+a+2 ≤ os.length := by omega
  have hp : (1:ℝ) < (os.length-k-a:ℕ) := by
    exact_mod_cast (show 1 < os.length-k-a by omega)
  apply le_of_mul_le_mul_right _ (mul_pos (zero_lt_one.trans hp) (sub_pos.mpr hp))
  rw [mul_right_comm (v:ℝ)]
  refine le_trans ?_ ((second a k s t input r (by omega) os hl).trans
    (mul_le_mul_of_nonneg_right (ratio a k hc hk hm) (expense_nonneg (Bundle.price_pos _).le)))
  simp only [Finset.expect_mul]
  exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ =>
    detects _ _ _ _ _ _ ha os hg
end Circuit.Cascade
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
