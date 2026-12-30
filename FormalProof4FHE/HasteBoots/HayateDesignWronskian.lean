module
public import FormalProof4FHE.HasteBoots.HayateDesignBasis
public import FormalProof4FHE.HasteBoots.HayateDesignCyclic

@[expose] public section
/-! The folded Wronskian of a basis of coefficient vectors on a multiplicative orbit. -/
namespace FormalProof4FHE.HasteBoots.HayateDesign
open Finset Module Polynomial
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {K N W r : ℕ}

open HayateOrbit

/-- Column j evaluates a row polynomial at g^j X. -/
def shifted (g : F) (j : Fin r) : (Fin K → F) →ₗ[F] F[X] where
  toFun v := ∑ d, C (v d * (g ^ d.val) ^ j.val) * X ^ d.val
  map_add' x y := by simp [add_mul,sum_add_distrib]
  map_smul' a x := by simp [smul_eq_C_mul,mul_sum,mul_assoc]

def wronskian (g : F) (v : Fin r → Fin K → F) :=
  (columns (shifted g) v).det

theorem shifted_eval (g : F) (v : Fin K → F) (j : Fin r) (i : Fin N) :
    (shifted g j v).eval (g ^ i.val) = row Fin.val (g ^ (i.val+j.val)) v := by
  simp only [shifted,LinearMap.coe_mk,AddHom.coe_mk,eval_finsetSum,eval_mul,
    eval_C,eval_pow,eval_X,row_apply]
  refine sum_congr rfl fun d _ => ?_
  rw [pow_add,mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm d.val j.val]
  ac_rfl

theorem cyclic_factor {g : F} (root : IsPrimitiveRoot g N) (width : r ≤ W + 1)
    {U : Submodule F (Fin K → F)} (b : Basis (Fin r) F U) (i : Fin N) :
    (X - C (g ^ i.val))^loss (first g i) (tailRows (W := W) g i) U ∣
      wronskian g (U.subtype ∘ b) := by
  apply window_factor (shifted g) inf_le_left b
  intro v hv j
  rw [shifted_eval]
  by_cases zero : j.val = 0
  · rw [zero,Nat.add_zero]
    exact hv.2.1
  let d : Fin W := ⟨j.val-1,by omega⟩
  have hz := congrFun (LinearMap.mem_ker.mp hv.2.2) d
  change row Fin.val (g ^ ((i.val + 1 + d.val) % N)) v = 0 at hz
  have e : g ^ ((i.val + 1 + d.val) % N) = g ^ (i.val + j.val) := by
    rw [show i.val + 1 + d.val = i.val + j.val by dsimp [d]; omega,
      show (i.val+j.val)%N = (i.val+j.val)%orderOf g from congrArg ((i.val+j.val)%·) root.eq_orderOf,
      pow_mod_orderOf]
  rw [e] at hz
  exact hz

theorem cyclic_product {g : F} (root : IsPrimitiveRoot g N) (width : r ≤ W + 1)
    {U : Submodule F (Fin K → F)} (b : Basis (Fin r) F U) :
    (∏ i : Fin N, (X - C (g ^ i.val))^loss (first g i) (tailRows (W := W) g i) U) ∣
      wronskian g (U.subtype ∘ b) := by
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ ne
    exact (isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr fun eq => ne (Fin.ext (root.pow_inj i.isLt j.isLt eq))).isUnit).pow
  · exact fun i _ => cyclic_factor root width b i

end
end FormalProof4FHE.HasteBoots.HayateDesign
