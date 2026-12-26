module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionAuxPlace

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionAuxPackage

open WhirGoldFour (K)
open WhirOtp (Memory eval pad)
open WhirGateLayout (Circuit)
open WhirLookupRegistration (Setup)
open WhirNativeFractionAuxPlace (Blank)
open WhirNativeFractionAuxStage (checks)
open WhirNativeFractionAuxSplit (total)
open WhirNativeFractionPbsCharge (native)
open WhirNativeFractionPbsRun (rotations)
open WhirNativeFractionEmptyGates (publicLayout)
open WhirPbsRelation (Claim)
open WhirPbsPlacement (package Fits gateEnd)
open WhirGkrCircuit (spec)
open WhirMultiplicity (circuit)
open WhirStageReader (Spec Package make check lift)
open WhirStageAllocation (rightSlot)
open WhirTerminalCircuit (built)
open WhirLiftTerminal (Stage fill)
open WhirTerminalMachine (Job)
noncomputable section

variable {n m k pl pr rl rr : ℕ} {l : Spec pl rl} {r : Spec pr rr} {br ks : Setup}

def compact (v : Package l r br ks n m k) (a : Memory) (z : K) :=
  checks a z v.job v.space (check _ v.left.payload) (check _ v.right.payload)
    (lift v.left) (lift v.right)

def Represents (c : Circuit n m k) (v : Package l r br ks n m k) (es : List ℕ) :=
  ∀ a z, total a z c = compact v a z + native z es * pad a 0

theorem registered (v : Package l r br ks n m k) (j : Job br ks n m k) (x : Claim)
    (w : Memory) (room : Fits v x (publicLayout j x w)) (empty : Blank v.job)
    (off : (rightSlot v.job v.space).val = 262330)
    (width : x.n = 1024) (count : x.d = 728) :
    Represents (circuit (spec (built (fill (make (package v x (publicLayout j x w) room))).layout)))
      v (rotations x) := by
  intro a z
  have eq := WhirNativeFractionAuxPlace.split a z v.job v.space
    (check _ v.left.payload) (check _ v.right.payload) (lift v.left) (lift v.right)
    _ room empty
  exact eq.trans (congrArg (compact v a z + ·) (WhirNativeFractionPbsCharge.registered
    a z v.job v.space (check _ v.left.payload) (check _ v.right.payload)
    (lift v.left) (lift v.right) (gateEnd j) x w room off width count))

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionAuxPackage
