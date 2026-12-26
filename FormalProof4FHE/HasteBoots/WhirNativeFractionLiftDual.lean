module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionLiftCoeff

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLiftDual

open WhirGoldFour (K basis)
open NativeFields (Goldilocks)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (eval_append)
open WhirNativeFractionPbsVector (coeff add_eq scale_eq total_eq)
open WhirNativeFractionAuxSplit (term)
open WhirLiftSource (Rep Target Lift Pairs Rows physical merged check equation original entry expand)
open WhirPulled (Lane Vector Source lift base)
open WhirUsedSources (Bank Id source rep)
open WhirGkrTerminal (Data point)
open WhirGkrLayout (Chain)
open WhirLookupRegistration (Setup)
open MatrixFold (Cube foldAll)
open NativeRootMessage (Digest)
noncomputable section

variable {m n p u : ℕ} {s : Setup} (a : Memory) (z : K)

open WhirNativeFractionMaskRows (geometric basisRow)

def form (z x : K) : K := ∑ j : Fin 4, z^j.val * lift (basis.equivFun x j)

theorem added (x y : K) : form z (x+y) = form z x + form z y := by
  simp only [form,map_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem linear (u : Goldilocks) (x : K) : form z (u • x) = u • form z x := by
  simp only [form,map_smul,Pi.smul_apply,smul_eq_mul,map_mul,Finset.smul_sum]
  simp only [Algebra.smul_def]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_left_comm _ _ _

theorem sum {I : Type} [Fintype I] (f : I → K) : form z (∑ i, f i) = ∑ i, form z (f i) := by
  simp only [form,map_sum,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

def dual (z c : K) (j : Fin 4) := form z (c * basis j)

def pulled (off : ℕ) (p : K) (w : Fin 4 → K) :=
  scaled p (joined fun i => [(off+i.val,w i)])

theorem weighted (off : ℕ) (p c : K) :
    eval a (pulled off p (dual z c)) = p * form z (c * pad a off) := by
  unfold pulled pad
  rw [eval_scaled,eval_joined,Module.Basis.equivFun_symm_apply,Finset.mul_sum _ _ c,sum]
  refine congrArg (p * ·) (Finset.sum_congr rfl (fun i _ => ?_))
  rw [mul_smul_comm,linear]
  simp only [dual,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]

theorem identity (off : ℕ) (p : K) :
    eval a (geometric off p z) = p * form z (pad a off) := by
  rw [geometric,basisRow,eval_scaled,eval_joined,form,pad,basis.equivFun.apply_symm_apply]
  refine congrArg (p * ·) (Finset.sum_congr rfl (fun i _ => ?_))
  simp only [eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Algebra.smul_def]
  exact mul_comm _ _

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLiftDual
