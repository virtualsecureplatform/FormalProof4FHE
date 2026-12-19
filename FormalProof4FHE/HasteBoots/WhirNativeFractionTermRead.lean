module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionTermFold

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionTermRead

open WhirGoldFour (K basis)
open WhirOtp (Memory Terms eval block pad scaled joined eval_scaled eval_block eval_joined)
open WhirStageWeights (eval_append)
open WhirNativeFractionPbsVector (coeff const_eq cell_eq add_eq scale_eq total_eq)
open WhirNativeFractionAuxSplit (term)
open WhirNativeFractionAuxTop (limb)
open WhirNativeFractionAuxInner (parentRow fresh)
open WhirNativeFractionGateLocations (L R leftWidth rightWidth leftPad rightPad)
open WhirNativeFractionAliasTerms (aliasTerms)
open WhirGkrTerminal (Data Test equation offset point challenge req firstBit secondBit)
open WhirTerminalCircuit (Layout Region beginAt)
open WhirGkrLayout (Chain)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (slots)
open WhirTopFraction (Row)
open WhirUsedSources (Bank Id source)
open WhirPulled (Query base pulled)
open WhirHonestNativeSchema (blind switchBank)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {m n k h : ℕ} {s t : Setup} (a : Memory) (z : K)

open WhirGkrTerminal (Column emit)
open WhirPulled (lift Source)
open WhirAuxBuilder (Linear)
variable {D : Type} {p : ℕ}

def compress (y : K) (v : D → K) : Column D → K
  | .tuple _ f => ∑ i, y^i.val * v (f i)
  | .affine _ _ f => ∑ i, WhirPulled.lift (f i).1 * v (f i).2

theorem emitted (y : K) (xs : D → Linear m) (f : D → K)
    (read : ∀ j, -(coeff a (xs j)) = f j) (col : Column D) :
    -(coeff a (emit y xs col)) = compress y f col := by
  cases col <;> simp only [emit,compress,add_eq,const_eq,zero_add,total_eq,scale_eq,
    ← Finset.sum_neg_distrib,← mul_neg,read]

theorem blockRead (src : Source p) (query : Query p h) (simple : query.post = none) :
    -coeff a (pulled (m := m) src query) = pad a src.off := by
  simp only [pulled,simple,total_eq,scale_eq]
  simp only [coeff,base,eval,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,Algebra.smul_def,Fin.val_castAdd,
    mul_neg,mul_one,Finset.sum_neg_distrib,neg_neg]
  rw [pad,Module.Basis.equivFun_symm_apply]
  exact Finset.sum_congr rfl fun j _ => by simp only [Algebra.smul_def,mul_comm]

open WhirNativeFractionTermFold (extractColumn)
open WhirGkrTerminal (q)
theorem extract (c : Chain s n m) (d : Data s) (i : Row s) (simple : (q c d).post = none)
    (noPad : d.shape.extra = 0) :
    -coeff a (extractColumn c d i) = compress (challenge c i).1
      (fun j => pad a (d.bank.off+4*j.val)) (d.columns (req i)) := by
  refine emitted a _ _ _ (fun j => ?_) _
  rw [blockRead a _ _ simple]
  simp only [source,noPad,Nat.add_zero,Nat.mul_comm _ 4]

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionTermRead
