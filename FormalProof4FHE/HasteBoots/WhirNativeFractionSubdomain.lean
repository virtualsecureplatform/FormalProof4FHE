module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionExchangeReady

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionSubdomain
open ConcreteNTTBitReverse (word word_lt word_involutive)
open WhirCosetEvaluation (reverse_bit domain value addr)
open WhirMainInner (generator)
open WhirNativeFractionExtension (square)
open WhirGoldFour (K)
open WhirLogSelection (Case)
open WhirHonestCompleteResponse (config)
noncomputable section

/-- Extending a bit-reversed transform by one bit keeps the old
symbols at exactly the same positions, including at zero. -/
theorem nested {b i : ℕ} (bits : b < 32) (lt : i < 2^b) :
    word (b+1) i = 2*word b i := by
  have hi := word_lt b i (by omega)
  have h : i < 2^(b+1) := by rw [pow_succ]; omega
  have f := reverse_bit (by omega : b+1 ≤ 64) hi false
  simp only [Bool.toNat_false,Nat.add_zero,Nat.zero_mul,Nat.zero_add,
    word_involutive b i (by omega) lt] at f
  exact (congrArg (word (b+1)) f.symm).trans (word_involutive _ _ (by omega)
    (by rw [pow_succ]; omega))

theorem included {b n i : ℕ} (le : b ≤ n) (width : n ≤ 32) (lt : i < 2^b) :
    generator n ^ word n i = generator b ^ word b i := by
  induction n, le using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have sub : i < 2^n := lt.trans_le (Nat.pow_le_pow_right (by decide) h)
    rw [nested (by omega) sub,pow_mul,sq,square n (by omega),ih (by omega)]

theorem reduce {b k : ℕ} (size : b+k ≤ 32) : generator (b+k) ^ (2^k) = generator b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_mul,Nat.add_succ,sq,square (b+k) (by omega),ih (by omega)]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionSubdomain
