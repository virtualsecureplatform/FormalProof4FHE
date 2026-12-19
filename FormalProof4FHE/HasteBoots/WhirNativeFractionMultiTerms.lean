module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionMultiTag

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionMultiTerms

open WhirGoldFour (K)
open WhirOtp (Memory Terms pad block eval scaled joined eval_block eval_scaled eval_joined)
open WhirStageWeights (eval_append)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (slots assignment)
open WhirNativeFractionGateLocations (L R leftWidth rightWidth)
open WhirNativeFractionMultiTag (groupAt topGroup bottomGroup)
open WhirGkrLayout (Chain)
open WhirHonestLookupReplay (reg)
open WhirMultiplicity (terms scale equation Registration)
open WhirNativeFractionAuxTop (limb)
open WhirNativeFractionAuxSplit (term)
open WhirNativeFractionAuxGkr (mult)
open WhirGkrCircuit (Plan spec)
noncomputable section

variable {n m k : ℕ} {s : Setup} (a : Memory) (z : K) (c : Chain s n m)

def groupWeight (p delta : K) (i : ℕ) := -p * delta^(i+1)

def sums (rot : Bool) (first width : ℕ) (p delta : K) :=
  joined fun i : Fin width =>
    limb (first + 28*i.val + 16) (groupWeight p delta (groupAt rot i.val))

def weights (d : Registration) (p : K) :=
  scaled p (terms d d.off) ++ limb (d.off+d.length) p

def column (rot : Bool) (p : K) :=
  sums rot (WhirTopFraction.start s) (slots s.keys) p c.stage.delta ++ weights (reg c) p

theorem equals (rot : Bool) (i : Fin n)
    (order : ∀ j : Fin (slots s.keys), (assignment s.keys j).val = groupAt rot j.val) :
    term a z i (equation (reg c) 0).aux = eval a (column c rot (z^(i.val+1))) := by
  simp only [term,equation,eval_append,eval_block,column,sums,weights,limb,
    eval_scaled,eval_joined,mul_add,Finset.mul_sum]
  rw [add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [WhirMultiplicity.sumTerms,eval_scaled,eval_block]
  change z^(i.val+1) * (-c.stage.delta^((assignment s.keys j).val+1) *
    pad a (WhirTopFraction.start s + 28*j.val + 16)) = _
  erw [order j]
  rw [groupWeight]
  ring

variable (d : Plan L R n m k)

def doubleColumn :=
  column d.left true (z^(d.left.stage.mult.val+1)) ++
    column d.right false (z^(d.right.stage.mult.val+1))

theorem compiled :
    mult a z (spec d) = eval a (doubleColumn z d) := by
  rw [doubleColumn,eval_append,← equals a z d.left true _ topGroup,
    ← equals a z d.right false _ bottomGroup]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionMultiTerms
