module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAliasTerms

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionTermSplit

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

open WhirNativeFractionAuxTerminal (terminals)
open WhirGkrTerminal (numerator denominator q)
variable (c : Chain s n m) (d : Data s)

def aliases :=
  ∑ r, z^(beginAt c+1+(WhirUsedSources.address d.bank r).val) *
    coeff a (WhirUsedSources.row (m := m) d.bank (q c d) r)

def power (i : Row s) := z^(beginAt c+1+WhirUsedSources.count d.bank+2*i.val)

def endpoint (i : Row s) :=
  power z c d i * coeff a (numerator c d i) +
    (power z c d i*z) * coeff a (denominator c d i)

def portion := ∑ i, z^(beginAt c+offset d i+1) * coeff a (equation c d i)

theorem parts :
    portion a z c d = aliases a z c d + ∑ i, endpoint a z c d i := by
  rw [portion,Fintype.sum_sum_type,aliases,Fintype.sum_prod_type]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [offset,equation,show beginAt c + (WhirUsedSources.address d.bank i).val + 1 =
      beginAt c + 1 + (WhirUsedSources.address d.bank i).val by omega]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two,endpoint,power,← pow_succ]
    simp only [offset,equation,Matrix.cons_val_zero,Matrix.cons_val_one,Fin.val_zero,Fin.val_one,
      Nat.add_zero]
    rw [show beginAt c + (WhirUsedSources.count d.bank + 2*i.val) + 1 =
      beginAt c + 1 + WhirUsedSources.count d.bank + 2*i.val by omega,
      show beginAt c + (WhirUsedSources.count d.bank + 2*i.val + 1) + 1 =
        beginAt c + 1 + WhirUsedSources.count d.bank + 2*i.val + 1 by omega]

theorem sides (l : Layout s t n m k) :
    terminals a z l = portion a z l.plan.left l.left.data + portion a z l.plan.right l.right.data := by
  rw [terminals,Fintype.sum_sum_type]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionTermSplit
