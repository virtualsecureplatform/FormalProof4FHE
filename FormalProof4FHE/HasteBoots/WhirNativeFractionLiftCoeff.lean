module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMaskTraceAt

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionLiftCoeff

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

def lanes (o : ℕ) : Vector p := fun j => a (o+j.val)

theorem column (x : Source p) (j : Lane p) :
    coeff a (base (m := m) x j) = - lift (lanes (p := p) a x.off j) := by
  simp only [coeff,base,eval,lanes,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,Algebra.smul_def,mul_neg,mul_one]

variable (xs : Pairs p) (route : Cube xs.length → Option (Fin u)) (x : Source p) (r : Rows p u)

def folded : Vector p :=
  foldAll xs (expand xs route (fun i => lanes a (entry r i).off))

theorem weighted (j : Lane p) :
    coeff a (check (m := m) xs route x r j) =
      lift (folded a xs route r j) - lift (lanes (p := p) a x.off j) := by
  simp only [check,add_eq,scale_eq,total_eq,column,neg_one_mul,mul_neg,Finset.sum_neg_distrib,
    neg_neg,folded,merged,Finset.sum_apply,Matrix.mulVec,dotProduct,map_sum,map_mul]
  rw [sub_eq_add_neg,add_comm]

variable (c : Chain s n m) (d : Data s) (v : Lift c d)

def raw (i : Rep d) : Vector d.shape.extra :=
  folded a ((original c d).toList.drop v.depth) (v.layout i) (v.rows i)

theorem contribution (i : Rep d) (j : Lane d.shape.extra) :
    coeff a (equation c d v (i,j)) = lift (raw a c d v i j) -
      lift (a (d.bank.off + i.val.val*(4+d.shape.extra) + j.val)) :=
  weighted a _ _ _ _ j

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionLiftCoeff
