module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeServices

@[expose] public section
/-! Every selected sum and difference is the canonical Solinas
representative. This covers both branches of the masked correction,
even when the unused candidate wraps modulo 2^64. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Prime
open NativeFields (goldilocksModulus)
open NativeFieldRepresentation (GoldWord)
open NativeGoldSolinas (Word)
open Source.Code (Entry Path Total)

def add (x y : Pack) : Pack := fun i => NativeGoldSolinas.add (x i) (y i)
def sub (x y : Pack) : Pack := fun i => NativeGoldSolinas.sub (x i) (y i)
def mul (x y : Pack) : Pack := fun i => NativeGoldSolinas.mul (x i) (y i)

theorem valid_neg (y : Quad) : valid (neg y) := fun _ => Nat.mod_lt _ (by decide)

theorem neg_eq (x : Word) : sub64 goldilocksModulus x.val = goldilocksModulus - x.val := by
  have h := x.isLt
  unfold sub64
  have : goldilocksModulus < 2^64 := by decide
  omega

theorem sum_exact (x y : Pack) : sum (bits x) (bits y) = bits (add x y) := by
  rw [sum,comparison_eq _ _ (valid_neg _) (valid_bits _)]
  funext i
  let a := x i
  let b := y i
  change (if decide (a.val < sub64 goldilocksModulus b.val) then add64 a.val b.val
    else sub64 a.val (sub64 goldilocksModulus b.val)) = NativeGoldSolinas.addRaw a b
  rw [neg_eq,add64,sub64,NativeGoldSolinas.addRaw]
  have := a.isLt
  have := b.isLt
  have : goldilocksModulus < 2^64 := by decide
  split_ifs <;> simp_all only [decide_eq_true_eq] <;> omega

theorem diff_exact (x y : Pack) : diff (bits x) (bits y) = bits (sub x y) := by
  rw [diff,comparison_eq _ _ (valid_bits _) (valid_bits _)]
  funext i
  let a := x i
  let b := y i
  change (if decide (a.val < b.val) then add64 a.val (sub64 goldilocksModulus b.val)
    else sub64 a.val b.val) = NativeGoldSolinas.subRaw a b
  rw [neg_eq,add64,sub64,NativeGoldSolinas.subRaw]
  have := a.isLt
  have := b.isLt
  have : goldilocksModulus < 2^64 := by decide
  split_ifs <;> simp_all only [decide_eq_true_eq] <;> omega

theorem plus_return (x y : Pack) : plus x y = some (reg (bits (add x y))) := by
  rw [sum_eq,sum_exact]

theorem minus_return (x y : Pack) : minus x y = some (reg (bits (sub x y))) := by
  rw [diff_eq,diff_exact]

end Prime
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
