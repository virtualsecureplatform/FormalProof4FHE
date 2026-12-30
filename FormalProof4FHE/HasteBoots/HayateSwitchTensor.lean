module
public import FormalProof4FHE.HasteBoots.HayateSwitchSchedules

@[expose] public section
/-! Tensor contraction in the verifier. Column bits come first and the consumed row bits are least significant first. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Plan
variable {E : Type} [Field E] {m d k : ℕ}

def contract (γ : Fin d → E) (f : Fin d → Bool → E) :=
  ∏ i, (f i false + γ i * (f i true - f i false))

theorem contract_eq (γ : Fin d → E) (f : Fin d → Bool → E) :
    combine γ (fun r => ∏ i, f i (r i)) = contract γ f := by
  let g (i : Fin d) (b : Bool) := low (γ i) b * f i b
  calc
    _ = ∑ r : Bits d, ∏ i, g i (r i) := by
      simp only [combine,eqWeight,g,prod_mul_distrib]
    _ = ∏ i, ∑ b, g i b := (Fintype.prod_sum g).symm
    _ = _ := by
      apply prod_congr rfl
      intro i _
      rw [Fintype.sum_bool]
      simp [g,low]
      ring

theorem low_bit (j : Fin k) (h : k = 2^m) (r : ℕ) (i : Fin m) :
    (r*k + j.val).testBit i.val = j.val.testBit i.val := by
  have id := Nat.testBit_mod_two_pow (r*k+j.val) m i.val
  rw [show 2^m = k from h.symm,mul_comm r,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt,
    decide_eq_true i.isLt,Bool.true_and] at id
  simpa only [mul_comm r] using id.symm

theorem high_bit (j : Fin k) (h : k = 2^m) (r i : ℕ) :
    (r*k + j.val).testBit (m+i) = r.testBit i := by
  rw [add_comm m i,Nat.testBit_add,← h,mul_comm r,Nat.mul_add_div
    (Nat.zero_le _ |>.trans_lt j.isLt),Nat.div_eq_of_lt j.isLt,add_zero]

variable {p q : Plan E}

theorem split_entry (h : p.k = 2^q.d * q.k) (r : Bits q.d) (j : q.Input) :
    ((rowMajor p q h).symm (r,j)).val = ((bitIndex q.d).symm r).val * q.k + j.val := by
  obtain ⟨x,rfl⟩ := (bitIndex q.d).surjective r
  rw [Equiv.symm_apply_apply]
  exact rowMajor_address p q h x j

theorem split_test_low (h : p.k = 2^q.d * q.k) (cap : q.k = 2^q.m)
    (r : Bits q.d) (j : q.Input) (i : Fin q.m) :
    ((rowMajor p q h).symm (r,j)).val.testBit i.val = j.val.testBit i.val := by
  rw [split_entry,low_bit j cap]

theorem split_test_high (h : p.k = 2^q.d * q.k) (cap : q.k = 2^q.m)
    (r : Bits q.d) (j : q.Input) (i : Fin q.d) :
    ((rowMajor p q h).symm (r,j)).val.testBit (q.m+i.val) = r i := by
  rw [split_entry,high_bit j cap]
  exact congrFun ((bitIndex q.d).apply_symm_apply r) i


end
end FormalProof4FHE.HasteBoots.HayateSwitch
