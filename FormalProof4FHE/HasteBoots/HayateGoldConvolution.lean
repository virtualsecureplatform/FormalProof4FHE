module
public import FormalProof4FHE.HasteBoots.HayateGoldWide
public import FormalProof4FHE.HasteBoots.HayateSwitchGoldWire

@[expose] public section
/-! The two anti-diagonals of each output coordinate. The direct and
wrapped terms follow the scalar kernel order. Their disjoint union
implements the power-basis multiplication table for X⁶ − 7. -/
namespace FormalProof4FHE.HasteBoots.HayateGoldSix.Lazy

open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

open Finset
open HayateSwitch.Wire (Sextic value sextic value_sextic)
open NativeExtensionDescriptor (product_coordinate)

abbrev IJ := Fin 6 × Fin 6

def direct : Fin 6 → List IJ
  | 0 => [(0,0)]
  | 1 => [(0,1),(1,0)]
  | 2 => [(0,2),(1,1),(2,0)]
  | 3 => [(0,3),(1,2),(2,1),(3,0)]
  | 4 => [(0,4),(1,3),(2,2),(3,1),(4,0)]
  | 5 => [(0,5),(1,4),(2,3),(3,2),(4,1),(5,0)]

def wrapped : Fin 6 → List IJ
  | 0 => [(1,5),(2,4),(3,3),(4,2),(5,1)]
  | 1 => [(2,5),(3,4),(4,3),(5,2)]
  | 2 => [(3,5),(4,4),(5,3)]
  | 3 => [(4,5),(5,4)]
  | 4 => [(5,5)]
  | 5 => []

def diagonal (n : ℕ) := univ.filter (fun ij : IJ => ij.1.val + ij.2.val = n)

theorem direct_eq (k : Fin 6) :
    (direct k).Nodup ∧ (direct k).length = k.val+1 ∧
    (direct k).toFinset = diagonal k.val := by
  fin_cases k <;> decide +kernel

theorem wrapped_eq (k : Fin 6) :
    (wrapped k).Nodup ∧ (wrapped k).length = 5-k.val ∧
    (wrapped k).toFinset = diagonal (k.val+6) := by
  fin_cases k <;> decide +kernel

def prod (a b : Sextic) (ij : IJ) := (a ij.1).val * (b ij.2).val

def coeff (a b : Sextic) (l : List IJ) : ℕ := (l.map (prod a b)).sum

def convolution (a b : Sextic) (k : Fin 6) : ℕ :=
  coeff a b (direct k) + coeff a b (wrapped k) * 7

theorem mono (i j k : Fin 6) :
    basis.equivFun (basis i * basis j) k =
      (if i.val+j.val = k.val then 1 else 0) +
      (if i.val+j.val = k.val+6 then 7 else 0) := by
  rw [product_coordinate basis _ 7 basis_power
    (root_X_pow_sub_C_pow 6 (7 : Goldilocks))]
  split_ifs <;> first | omega | simp

theorem convolution_eq (a b : Sextic) (k : Fin 6) :
    (convolution a b k : Goldilocks) = basis.equivFun (value a * value b) k := by
  rw [convolution,coeff,coeff,← List.sum_toFinset _ (direct_eq k).1,
    ← List.sum_toFinset _ (wrapped_eq k).1,(direct_eq k).2.2,(wrapped_eq k).2.2,
    diagonal,diagonal,sum_filter,sum_filter,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sum,Nat.cast_sum,Nat.cast_ofNat,sum_mul,← sum_add_distrib,
    Fintype.sum_prod_type]
  unfold value
  simp only [Module.Basis.equivFun_symm_apply,sum_mul,mul_sum,map_sum,Finset.sum_apply,
    smul_mul_assoc,mul_smul_comm,map_smul,Pi.smul_apply,smul_eq_mul,mono]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [prod,WhirMultiProof.baseValue,Nat.cast_mul,apply_ite Nat.cast,Nat.cast_zero]
  split_ifs <;> ring


end
end FormalProof4FHE.HasteBoots.HayateGoldSix.Lazy
