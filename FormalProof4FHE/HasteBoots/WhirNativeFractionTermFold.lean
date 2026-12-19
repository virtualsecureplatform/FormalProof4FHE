module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionTermSplit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionTermFold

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

open WhirNativeFractionTermSplit (endpoint power)
open WhirGkrTerminal (numerator denominator fold last emit q)
open WhirGkrLayout (Index)
variable (c : Chain s n m) (d : Data s) (i : Row s)

def extractColumn :=
  emit (m := m) (challenge c i).1 (fun r => pulled (source d.bank r) (q c d)) (d.columns (req i))

def childTerms (off : ℕ) (mu p z : K) :=
  parentRow off (-p) (-(p*z)) mu

theorem endFold (first : ℕ) (eq : ∀ j, (last c i j).off = first + 4*j.val) :
    endpoint a z c d i =
      eval a (childTerms first (point c 0) (power z c d i) z) +
      (power z c d i*z) * (-coeff a (extractColumn c d i)) := by
  have pos : ∀ u : Fin 2, (last c i (firstBit u)).off = first + 8*u.val ∧
      (last c i (secondBit u)).off = first + 8*u.val+4 := by
    intro u
    rw [eq,eq,firstBit,secondBit]
    dsimp only
    omega
  simp only [endpoint,numerator,denominator,fold,add_eq,scale_eq,cell_eq,const_eq,
    (pos _).1,(pos _).2,Fin.val_zero,Fin.val_one,Nat.mul_zero,Nat.mul_one,Nat.add_zero,
    childTerms,parentRow,limb,eval_append,eval_scaled,eval_block,extractColumn,
    show first+8+4 = first+12 by omega]
  ring

theorem lastInputs (j : Index s) (lastLayer : j.val + 1 = s.layers) :
    (∀ u, (last c i u).off = fresh j + 28*i.val + 4*u.val) ∧
      point c 0 = (c.layers j).mu := by
  rcases s with ⟨keys,off,_|k,fit⟩
  · change j.val + 1 = 0 at lastLayer
    omega
  · change j.val + 1 = k+1 at lastLayer
    rcases j with ⟨j,hj⟩
    have e : j = k := Nat.succ.inj lastLayer
    subst j
    constructor
    · intro u
      simp only [last,WhirGkrTerminal.inputs,WhirGkrLayout.child,WhirGkrLayout.base,
        WhirGkrLayout.ordinal,fresh,WhirNativeFractionAuxInner.inner,Nat.mul_add,← Nat.add_assoc]
    · rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionTermFold
