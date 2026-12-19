module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuxInner

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuxLayer

open WhirGoldFour (K)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (eval_append)
open WhirGateLayout (Circuit)
open WhirLookupRegistration (Setup)
open WhirGkrCircuit (Plan spec full design allRows)
open WhirAuxBuilder (Linear Patch)
open WhirMultiplicity (circuit Lookup)
noncomputable section

variable {n m k : ℕ} {s br ks : Setup} (a : Memory) (z : K)

open WhirNativeFractionAuxSplit (term portion)
open WhirNativeFractionAuxTop (limb output_eq)
open WhirNativeFractionPbsVector (coeff const_eq cell_eq add_eq scale_eq total_eq)
open WhirGkrLayout (Chain Index base previous point product maskBase eqValue ordinal)
open WhirGkrLayer (parent mix children weightP weightQ mask startEq endEq)
open WhirTopFraction (Row)
open WhirLookupLayout (slots)
open WhirGateLayout (sw ew)

variable (c : Chain s n m) (j : Index s) (i : Row s)

open WhirNativeFractionAuxInner (old fresh row parentValue childValue parentRow childRow)

def pairs (p : K) := joined fun i : Row s =>
  let x := -p * (c.layers j).alpha^(2*i.val)
  row (old j + 28*i.val) (fresh j + 28*i.val)
    x (x*(c.layers j).alpha) (point c j 0) (z * eqValue c j)

def blinds (p : K) := joined fun u : Fin (1+3*(j.val+1)) =>
  limb (maskBase s j + u.val*4) (p * c.zk * (sw u + z * ew (c.layers j).rho u))

theorem pairsEval (p : K) :
    p * (∑ i, coeff a (parent c j i)) + p*z * (∑ i, coeff a (children c j i)) =
      eval a (pairs z c j p) := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,pairs,eval_joined]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [parentValue,childValue,row,eval_append]
  simp only [weightP,weightQ,pow_succ,mul_neg,mul_assoc,mul_left_comm,mul_comm]

theorem maskValue (w : Fin (1+3*(j.val+1)) → K) :
    coeff a (mask c j w) = ∑ u, c.zk * w u * pad a (maskBase s j + u.val*4) := by
  rw [mask,total_eq]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [scale_eq,coeff,WhirGkrLayer.coeff,eval_block]

theorem blindsEval (p : K) :
    p * coeff a (mask c j sw) + p*z * coeff a (mask c j (ew (c.layers j).rho)) =
      eval a (blinds z c j p) := by
  rw [maskValue,maskValue,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,blinds,
    eval_joined]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [limb,eval_scaled,eval_block]
  ring

theorem layer (p : K) :
    p * coeff a (startEq c j) + p*z * coeff a (endEq c j) =
      eval a (pairs z c j p ++ blinds z c j p) := by
  rw [eval_append,← pairsEval,← blindsEval]
  simp only [startEq,endEq,add_eq,const_eq,total_eq,zero_add,mul_add]
  abel

def layerPart := joined fun j : Index s =>
  let p := z^(c.stage.loc.eqBase + 3*slots s.keys + 2*j.val + 1)
  pairs z c j p ++ blinds z c j p

theorem layers :
    portion a z (WhirGkrLayer.patch c) = eval a (layerPart z c) := by
  unfold portion layerPart
  rw [Fintype.sum_prod_type,eval_joined]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_two,← layer]
  simp only [term,WhirGkrLayer.patch,WhirGkrLayout.rowAt,WhirGkrLayout.position,Matrix.cons_val,
    Fin.val_zero,Fin.val_one,Nat.add_zero,coeff]
  rw [pow_succ z (_+1)]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuxLayer
