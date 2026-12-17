module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeLookup

@[expose] public section
/-! Canonical witnesses for the one-bit blind rotation comparison and
the radix-32 key switch borrow chain in packed_decomposition/canonical/gkr.rs. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeDigits
open NativeFields (Goldilocks goldilocksModulus)
noncomputable section

def digit (x : Goldilocks) (bits i : ℕ) := x.val / (2^bits)^i % 2^bits

def flag (x : Goldilocks) : ℕ := if x.val / 4294967296 = 4294967295 then 1 else 0

def high (x : Goldilocks) := digit x 8 4 + digit x 8 5 + digit x 8 6 + digit x 8 7

theorem bytes (x : Goldilocks) (i : ℕ) : digit x 8 i < 256 :=
  Nat.mod_lt _ (by decide)

theorem clear (x : Goldilocks) (h : flag x ≠ 0) (i : Fin 4) : digit x 8 i = 0 := by
  have small : x.val < 18446744069414584321 := x.val_lt
  unfold flag at h
  split at h
  · have eq : x.val = 18446744069414584320 := by omega
    unfold digit
    rw [eq]
    revert i
    decide
  · contradiction

theorem check (x : Goldilocks) : 1 ≤ 1020 + flag x - high x ∧ high x ≤ 1020 ∧
    1020 + flag x - high x ≤ 1021 := by
  have a := bytes x 4
  have b := bytes x 5
  have c := bytes x 6
  have d := bytes x 7
  have top : high x = 1020 → x.val / 4294967296 = 4294967295 := by
    have small : x.val < 18446744069414584321 := x.val_lt
    unfold high
    have carry (i : ℕ) : digit x 8 i + 256 * (x.val / 256^(i+1)) = x.val / 256^i := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      exact Nat.mod_add_div _ _
    have e := carry 4
    have f := carry 5
    have g := carry 6
    have k := carry 7
    norm_num at e f g k
    omega
  unfold high at *
  unfold flag
  split <;> omega

def bound (i : ℕ) := (goldilocksModulus - 1) / 32^i % 32
def bit (a b : ℕ) : ℕ := if b < a then 1 else 0
def borrow (x : Goldilocks) (i : ℕ) :=
  bit (x.val % 32^i) ((goldilocksModulus - 1) % 32^i)

theorem binary (x : Goldilocks) (i : ℕ) : borrow x i < 2 := by
  unfold borrow bit
  split <;> decide

theorem transition (x : Goldilocks) (i : ℕ) :
    borrow x (i+1) = bit (digit x 5 i + borrow x i) (bound i) := by
  let m := 32^i
  let y := goldilocksModulus - 1
  have p : 0 < m := by unfold m; positivity
  have a := Nat.mod_lt x.val p
  have b := Nat.mod_lt y p
  change bit (x.val % 32^(i+1)) (y % 32^(i+1)) =
    bit (x.val / m % 32 + bit (x.val % m) (y % m)) (y / m % 32)
  rw [pow_succ,Nat.mod_mul,Nat.mod_mul]
  change bit (x.val % m + m * (x.val / m % 32)) (y % m + m * (y / m % 32)) = _
  rcases lt_trichotomy (x.val / m % 32) (y / m % 32) with h|h|h
  · have le := Nat.mul_le_mul_left m h
    rw [Nat.mul_succ] at le
    unfold bit
    split_ifs <;> omega
  · rw [h]
    unfold bit
    split_ifs <;> omega
  · have le := Nat.mul_le_mul_left m h
    rw [Nat.mul_succ] at le
    unfold bit
    split_ifs <;> omega

theorem first (x : Goldilocks) : borrow x 1 = bit (digit x 5 0) (bound 0) := by
  rw [transition x 0,show borrow x 0 = 0 by simp [borrow,bit,Nat.mod_one],Nat.add_zero]

theorem last (x : Goldilocks) : digit x 5 12 + borrow x 12 ≤ 15 := by
  have small : x.val < 18446744069414584321 := x.val_lt
  have e : borrow x 13 = 0 := by
    unfold borrow
    rw [Nat.mod_eq_of_lt (show x.val < 32^13 by norm_num; omega),
      Nat.mod_eq_of_lt (show goldilocksModulus - 1 < 32^13 by decide)]
    unfold bit
    change (if 18446744069414584320 < x.val then 1 else 0) = 0
    split <;> omega
  rw [transition x 12,show bound 12 = 15 by decide] at e
  unfold bit at e
  split at e <;> omega

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeDigits
