module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPbsCharge

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPbsSlice

open WhirGoldFour (K)
open WhirOtp (Memory eval pad)
open WhirPbsEmit (Block)
open WhirPbsPlacement (place pos at_position gateEnd)
open WhirGateLayout (Circuit)
open WhirLookupRegistration (Setup)
open WhirStageAllocation (Space Mask rightSlot)
open WhirTerminalMachine (Job)
open WhirNativeFractionEmptyGates (publicLayout)
open WhirNativeFractionPbsCharge (region native)
open WhirNativeFractionPbsRun (rotations)
open WhirPbsRelation (Claim)
open WhirHonestNativeGates (publicDigits extra)
open WhirPbsHonest (honest)
open WhirPbsCompiler (compile)
noncomputable section
variable {n m k : ℕ} {br ks : Setup}

def range (c : Circuit n m k) (a : Memory) (z : K) (start len : ℕ) :=
  ∑ i : Fin len, if h : start+i.val < n then
    z^(start+i.val+1) * eval a (c.equations ⟨start+i.val,h⟩).aux else 0

def Captures (c : Circuit n m k) (es : List ℕ) :=
  ∀ a z, range c a z 262331 extra = native z es * pad a 0

theorem regionEq (j : Job br ks n m k) (s : Space j) (a : Memory) (z : K)
    (b : Block m) (fit : (rightSlot j s).val + 1 + b.rows.length ≤ n)
    (c : Circuit n m k) :
    region a z j s b fit c = range c a z ((rightSlot j s).val+1) b.rows.length := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dite_eq_left (by omega)]
  rfl

open WhirStageReader (Spec)
open WhirStageReader (Package make)
open WhirPbsPlacement (package Fits)
open WhirTerminalCircuit (built)
open WhirLiftTerminal (fill)
open WhirGkrCircuit (spec)
open WhirMultiplicity (circuit)
variable {pl pr rl rr : ℕ} {l : Spec pl rl} {r : Spec pr rr}

theorem installed (v : Package l r br ks n m k) (j : Job br ks n m k) (x : Claim) (w : Memory)
    (room : Fits v x (publicLayout j x w))
    (off : (rightSlot v.job v.space).val = 262330)
    (width : x.n = 1024) (count : x.d = 728) :
    Captures (circuit (spec (built (fill (make (package v x (publicLayout j x w) room))).layout)))
      (rotations x) := by
  intro a z
  have len : (compile x (publicLayout j x w)).rows.length = extra := by
    have h := WhirHonestGateLayout.compiled (gateEnd j) x (publicDigits m x.n) w
      (by rw [(WhirHonestNativeGates.size _ _).1,Nat.add_zero]; exact j.layout.plan.right.gates)
    exact h.length.trans (WhirHonestNativeGates.native _ x width count)
  let t := make v
  have eq := WhirNativeFractionPbsCharge.registered a z v.job v.space
    (WhirStageReader.check _ v.left.payload) (WhirStageReader.check _ v.right.payload)
    t.left t.right (gateEnd j) x w room off width count
  erw [regionEq v.job v.space a z _ room,off,len] at eq
  exact eq

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPbsSlice
