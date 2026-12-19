module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyCoset

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyBlock
open WhirCosetEvaluation (inverses)
open WhirCosetFold (Block layer pair even odd)
open WhirNativeFractionVerifyCoset (inverse)
open WhirMainInner (generator)
open ConcreteNTTBitReverse (word)
open WhirGoldFour (K)
noncomputable section

variable {b k d : ℕ} (p : Fin (2^b)) (x : K)

def flat (a : Block K d) (i : ℕ) := if h : i < 2^d then a ⟨i,h⟩ else 0

def halve (k : ℕ) (a : Block K (d+1)) : Block K d :=
  layer (inverses (generator (b+k)) k p d) a x

def factor (p : Fin (2^b)) (d j : ℕ) :=
  (generator (b+(d+1)) ^ word (b+(d+1)) (p.val*2^(d+1)+2*j))⁻¹

theorem write (a : Block K (d+1)) (j : ℕ) (width : b+k ≤ 32) (le : d < k)
    (lt : j < 2^d) :
    pair (factor p d j) (flat a (2*j)) (flat a (2*j+1)) x =
      flat (halve p x k a) j := by
  have h : 2*j+1 < 2^(d+1) := by rw [pow_succ];omega
  simp only [flat,dite_eq_left h,dite_eq_left (Nat.lt_of_succ_lt h),dite_eq_left lt,
    halve,layer,inverse width le,even,odd,factor]

theorem valid (j : ℕ) (lt : j < 2^d) :
    p.val * 2^(d+1)+2*j < 2^(b+(d+1)) := by
  have bound := Nat.mul_le_mul_right (2^(d+1)) (Nat.succ_le_of_lt p.isLt)
  rw [Nat.succ_mul] at bound
  rw [pow_add 2 b (d+1)]
  have : 2*j < 2^(d+1) := by rw [pow_succ];omega
  exact lt_of_lt_of_le (Nat.add_lt_add_left this _) bound

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionVerifyBlock
