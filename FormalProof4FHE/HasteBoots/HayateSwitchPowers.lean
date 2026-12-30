module
public import FormalProof4FHE.HasteBoots.HayateSwitchFactors

@[expose] public section
/-! Geometric terms in the optimized residual. The first high-bit factor uses x^k and each following factor squares the previous power. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Plan
variable {B E : Type} [Field B] [Field E] [Algebra B E] {d : ℕ}

theorem power_bits (x : E) (n : ℕ) (h : n < 2^d) :
    x^n = ∏ i : Fin d, if n.testBit i.val then x^(2^i.val) else 1 := by
  induction d generalizing x n with
  | zero =>
    simp only [pow_zero] at h
    simp [show n = 0 by omega]
  | succ d ih =>
    have cap : n/2 < 2^d := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      exact h
    have bit : x^(n%2) = (if n.testBit 0 then x else 1) := by
      simp only [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one n with eq | eq <;> simp [eq]
    rw [Fin.prod_univ_succ]
    calc
      _ = x^(n%2) * (x^2)^(n/2) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
      _ = _ := by
        rw [bit,ih _ _ cap]
        simp only [Fin.val_zero,pow_zero,pow_one,Fin.val_succ,Nat.testBit_add_one,
          ← pow_mul,← pow_succ']


structure Power (B E : Type) where
  x : B
  scale : E

namespace Power

def value (u : Power B E) (j : ℕ) := u.scale * algebraMap B E (u.x^j)

def rescale (c : E) (u : Power B E) : Power B E := ⟨u.x,c*u.scale⟩

theorem value_rescale (x : E) (u : Power B E) (j : ℕ) :
    (rescale x u).value j = x*u.value j := by simp [value,rescale,mul_assoc]

def high (k : ℕ) (x : B) (i : Fin d) (b : Bool) : E :=
  if b then algebraMap B E ((x^k)^(2^i.val)) else 1

def shrink (u : Power B E) (k : ℕ) (γ : Fin d → E) : Power B E :=
  ⟨u.x,u.scale * ∏ i, (1 + γ i * (algebraMap B E ((u.x^k)^(2^i.val)) - 1))⟩

theorem factors (u : Power B E) (k j : ℕ) (r : Bits d) :
    u.value (((bitIndex d).symm r).val * k + j) =
      u.value j * ∏ i, high (E := E) k u.x i (r i) := by
  obtain ⟨n,rfl⟩ := (bitIndex d).surjective r
  rw [Equiv.symm_apply_apply,value,value,mul_comm n.val,pow_add,pow_mul,map_mul,mul_comm _ (algebraMap B E (u.x^j)),← mul_assoc]
  apply congrArg (u.value j * ·)
  rw [power_bits (u.x^k) n.val n.isLt,map_prod]
  refine prod_congr rfl fun i _ => ?_
  change algebraMap B E (if n.val.testBit i.val then _ else _) = high k u.x i (n.val.testBit i.val)
  cases n.val.testBit i.val <;> simp [high]

theorem fold_plan {p q : Plan E} (h : p.k = 2^q.d * q.k)
    (u : Power B E) (γ : Fin q.d → E) (j : q.Input) :
    collapse γ (split (rowMajor p q h) (fun i => u.value i.val)) j =
      (u.shrink q.k γ).value j.val := by
  rw [collapse_eq]
  calc
    _ = u.value j.val * combine γ (fun r => ∏ i, high (E := E) q.k u.x i (r i)) := by
      rw [combine,combine,mul_sum]
      refine sum_congr rfl fun r _ => ?_
      change eqWeight γ r * u.value ((rowMajor p q h).symm (r,j)).val = _
      rw [split_entry,factors,mul_left_comm]
    _ = _ := by
      rw [contract_eq]
      simp only [value,shrink,contract,high,Bool.false_eq_true,↓reduceIte]
      exact mul_right_comm _ _ _

end Power


end
end FormalProof4FHE.HasteBoots.HayateSwitch
