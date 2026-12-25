module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuxSender

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuxTop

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
open WhirNativeFractionPbsVector (coeff const_eq cell_eq add_eq scale_eq total_eq)
open WhirGkrLayout (Chain Index base previous point product maskBase eqValue ordinal)
open WhirTopFraction (Row)
open WhirLookupLayout (slots)

def limb (i : ℕ) (w : K) := scaled w (block i)

theorem output_eq (x : WhirAuxBuilder.MulRow m) :
    coeff a (WhirAuxBuilder.output x) = -pad a x.off := by
  simp only [coeff,WhirAuxBuilder.output,eval_scaled,eval_block,neg_one_mul]

def topRow (cellBase prodBase : ℕ) (p q r : K) :=
  limb (cellBase + 20) p ++ limb (prodBase + 8) (-p) ++ limb (prodBase + 12) (-q) ++
  limb (prodBase + 16) (-r) ++ limb prodBase r ++ limb (prodBase + 4) r

variable (c : Chain s n m)

def topPart := joined fun i : Row s =>
  let p := z^(c.stage.loc.eqBase + 3*i.val + 1)
  topRow (WhirTopFraction.start s + 28*i.val) (WhirTopFraction.masks s + 20*i.val)
    p (p*z) (p*z*z)

theorem top :
    portion a z (WhirTopFraction.patch s c.stage.top c.stage.loc) = eval a (topPart z c) := by
  unfold portion topPart
  rw [Fintype.sum_prod_type,eval_joined]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three]
  simp only [term,WhirTopFraction.patch,WhirTopFraction.position,WhirTopFraction.checks,
    Matrix.cons_val,WhirAuxBuilder.add,WhirAuxBuilder.output,WhirAuxBuilder.scale,WhirAuxBuilder.cell,
    WhirAuxBuilder.constant,WhirTopFraction.product,WhirTopFraction.cells,WhirTopFraction.slot,
    eval_append,eval_scaled,eval_block,show eval a [] = 0 from rfl,topRow,limb]
  norm_num
  ring

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuxTop
