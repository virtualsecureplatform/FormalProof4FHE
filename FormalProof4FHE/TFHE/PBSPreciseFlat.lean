module
public import FormalProof4FHE.TFHE.PBSPreciseCert
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
/-- Reserve per gate, uniform over all nonempty prefixes up to m. -/
def fee (link : Bool) (m : ℕ) : ℚ :=
  1/2^630 + 1/2^79 +
    if link then 1/2^57 else (2:ℚ)^m / m / 2^637

def perGate (link : Bool) (d k m b : ℕ) : Bool :=
  decide (55 ≤ d ∧ d ≤ 256 ∧ (link → m ≤ 4933) ∧
    k*logTwoUpper ≤ gap d ∧ fee link m + outputCost d k ≤ 1/2^b)

theorem growth_ratio {g m : ℕ} (h₀ : 1 ≤ g) (hg : g ≤ m) :
    m * 2^g ≤ g * 2^m := by
  induction m, hg using Nat.le_induction with
  | base => exact le_rfl
  | succ m h ih =>
    calc
      _ ≤ (2*m)*2^g := Nat.mul_le_mul_right _ (by omega)
      _ = 2*(m*2^g) := mul_assoc _ _ _
      _ ≤ 2*(g*2^m) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

theorem reserve_le (f : Bool) {g m : ℕ} (h₀ : 1 ≤ g) (hg : g ≤ m) :
    reserve f g ≤ g * fee f m := by
  have hk : 1/(2:ℚ)^630 ≤ g * (1/(2:ℚ)^630) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast h₀)
  rw [reserve,fee,mul_add,mul_add]
  refine add_le_add (add_le_add hk le_rfl) ?_
  split
  · exact le_rfl
  rw [← mul_div_assoc,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((sub_le_self _ (by norm_num)).trans ?_) (by positivity)
  apply (le_div_iff₀ (show 0 < (m:ℚ) by exact_mod_cast (h₀.trans hg))).mpr
  rw [mul_comm]
  exact_mod_cast growth_ratio h₀ hg

theorem to_check {f : Bool} {d k m b g : ℕ}
    (hc : perGate f d k m b) (h₀ : 1 ≤ g) (hg : g ≤ m) :
    check f d k g (g * (1/2^b)) := by
  obtain ⟨ha,he,hl,hu,hb⟩ := of_decide_eq_true hc
  apply decide_eq_true
  refine ⟨ha,he,fun hf => hg.trans (hl hf),hu,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (show 0 ≤ (g:ℚ) by positivity))
  rw [mul_add]
  exact add_le_add (reserve_le f h₀ hg) le_rfl
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
