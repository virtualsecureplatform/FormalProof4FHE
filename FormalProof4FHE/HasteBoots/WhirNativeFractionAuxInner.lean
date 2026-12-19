module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuxTop

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuxInner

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

def inner (s : Setup) := WhirTopFraction.masks s + 20*slots s.keys
def old (j : Index s) := if j.val = 0 then WhirTopFraction.start s
  else inner s + 28*((j.val-1)*slots s.keys)
def fresh (j : Index s) := inner s + 28*(j.val * slots s.keys)

theorem offset (u : Fin 4) :
    (previous c j i u).off = old j + 28*i.val + 4*u.val := by
  rcases j with ⟨_|t,h⟩
  · fin_cases u <;> rfl
  · simp only [previous,WhirGkrLayout.child,base,ordinal,old,inner,Nat.add_one_ne_zero,↓reduceIte,
      Nat.add_sub_cancel,Nat.mul_add,← Nat.add_assoc]

theorem productOffset (u : Fin 3) :
    (product c j i u).off = fresh j + 28*i.val + 16 + 4*u.val := by
  simp only [product,base,ordinal,fresh,inner,Nat.mul_add,← Nat.add_assoc]

def parentRow (off : ℕ) (x y w : K) :=
  limb off (x * (1-w)) ++ limb (off+4) (x*w) ++
  limb (off+8) (y * (1-w)) ++ limb (off+12) (y*w)

def childRow (off : ℕ) (x y : K) :=
  limb (off+16) x ++ limb (off+20) x ++ limb (off+24) y

def row (before after : ℕ) (x y w t : K) :=
  parentRow before x y w ++ childRow after (x*t) (y*t)

theorem parentValue (p : K) :
    p * coeff a (parent c j i) = eval a
      (parentRow (old j + 28*i.val) (-p * weightP c j i) (-p * weightQ c j i) (point c j 0)) := by
  simp only [parent,mix,add_eq,scale_eq,cell_eq,offset,parentRow,limb,
    eval_append,eval_scaled,eval_block]
  norm_num
  ring

theorem childValue (p : K) :
    p * coeff a (children c j i) = eval a (childRow (fresh j + 28*i.val)
      (-p * weightP c j i * eqValue c j) (-p * weightQ c j i * eqValue c j)) := by
  simp only [children,add_eq,scale_eq,output_eq,productOffset,childRow,limb,
    eval_append,eval_scaled,eval_block]
  norm_num
  ring

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuxInner
