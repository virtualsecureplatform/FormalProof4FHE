module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPoints

@[expose] public section
/-! Expand Boolean suffix weights from the high end and update the
equality prefix as each sumcheck coordinate becomes available. -/
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionWeights
open WhirGoldFour (K)
open WhirGateCubic (Vec equality cut)
open WhirGateMask (point)
open WhirNativeFractionPoints (suffix lowBit)
open Finset
noncomputable section

def factor (a x : K) := (1-a)*(1-x)+a*x

theorem line (a x : K) : factor a x = 1-a + x*(a-(1-a)) := by
  rw [factor]
  ring

variable {n : ℕ} (r z : Vec n) (i : Fin n)

def prior (l : ℕ) := ∏ p : Fin n, if p.val < l then factor (r p) (z p) else 1

theorem initial : prior r z 0 = 1 := by simp [prior]

theorem update : prior r z (i.val+1) = prior r z i.val * factor (r i) (z i) := by
  unfold prior
  conv_rhs => rhs; rw [← Fintype.prod_ite_eq' i (fun p => factor (r p) (z p))]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  by_cases eq : p = i
  · simp [eq]
  have h : p.val < i.val+1 ↔ p.val < i.val := by omega
  simp only [h,ite_eq_right eq,mul_one]

def weight (l stop j : ℕ) := ∏ p : Fin n,
  if l ≤ p.val ∧ p.val < stop then
    if j.testBit (p.val-l) then r p else 1-r p
  else 1

theorem empty (l stop j : ℕ) (le : stop ≤ l) : weight r l stop j = 1 := by
  apply prod_eq_one
  intro p _
  rw [ite_eq_right (by omega)]

theorem expand (stop j b : ℕ) (h : i.val < stop) (bit : b < 2) :
    weight r i.val stop (2*j+b) =
      (if b = 1 then r i else 1-r i) * weight r (i.val+1) stop j := by
  unfold weight
  conv_rhs => lhs; rw [← Fintype.prod_ite_eq' i (fun p => if b = 1 then r p else 1-r p)]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  by_cases eq : p = i
  · subst p
    simp [h,Nat.testBit_zero,Nat.mod_eq_of_lt bit]
  rw [ite_eq_right eq,one_mul]
  have iff : (i.val ≤ p.val ∧ p.val < stop) ↔ (i.val+1 ≤ p.val ∧ p.val < stop) := by omega
  rw [if_congr iff rfl rfl]
  split
  · rw [show p.val-i.val = p.val-(i.val+1)+1 by omega,
      ← Nat.testBit_div_two,Nat.mul_add_div (by decide),Nat.div_eq_of_lt bit,add_zero]
  · rfl

theorem splitAt (j : ℕ) (x : K) :
    equality r (cut z i (suffix i j) x) =
      prior r z i.val * factor (r i) x * weight r (i.val+1) n j := by
  unfold equality prior weight
  conv_rhs => lhs; rhs; rw [← Fintype.prod_ite_eq' i (fun p => factor (r p) x)]
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  by_cases eq : p = i
  · simp [eq,cut,factor]
  by_cases lt : p < i
  · simp only [cut,ite_eq_left lt,ite_eq_left (show p.val < i.val from lt),
      ite_eq_right eq,ite_eq_right (show ¬ (i.val+1 ≤ p.val ∧ p.val < n) by omega),mul_one]
    rfl
  simp only [cut,ite_eq_right lt,ite_eq_right eq,ite_eq_right (show ¬ p.val < i.val from lt),
    ite_eq_left (show i.val+1 ≤ p.val ∧ p.val < n by omega),one_mul,point,suffix]
  by_cases h : j.testBit (p.val-(i.val+1)) = true <;> simp [h]

variable {k : ℕ} (a : Vec (k+1))

private theorem top (l j : ℕ) (le : l ≤ k) :
    weight a l (k+1) j = weight a l k j *
      (if j.testBit (k-l) then a (Fin.last k) else 1-a (Fin.last k)) := by
  unfold weight
  conv_rhs => rhs; rw [← Fintype.prod_ite_eq' (Fin.last k)
    (fun p => if j.testBit (k-l) then a p else 1-a p)]
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  by_cases h : p = Fin.last k
  · simp [h,le]
  have lt : p.val < k := by
    have ne : p.val ≠ k := fun e => h (Fin.ext e)
    omega
  simp only [ite_eq_right h,mul_one,lt,p.isLt]

theorem copies (l j : ℕ) (le : l ≤ k) (lt : j < 2^(k-l)) :
    weight a l (k+1) j + weight a l (k+1) (2^(k-l)+j) = weight a l k j := by
  have same : weight a l k (2^(k-l)+j) = weight a l k j := by
    apply prod_congr rfl
    intro p _
    split
    · rw [lowBit _ _ _ (by omega)]
    · rfl
  rw [top a _ _ le,top a _ _ le,Nat.testBit_two_pow_add_eq,
    Nat.testBit_eq_false_of_lt lt,same]
  simp
  ring

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionWeights
