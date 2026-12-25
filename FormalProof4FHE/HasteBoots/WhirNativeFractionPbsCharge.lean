module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionPbsSlots

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionPbsCharge

open WhirGoldFour (K)
open WhirOtp (Memory eval pad)
open WhirAuxBuilder (Linear)
open WhirPbsEmit (Block)
open WhirPbsPlacement (place pos at_position)
open WhirGateLayout (Circuit)
open WhirLookupRegistration (Setup)
open WhirStageAllocation (Space Mask rightSlot)
open WhirTerminalMachine (Job)
open WhirLiftSource (Lift)
open WhirNativeFractionPbsPower (poly poly_get)
open WhirNativeFractionPbsVector (coeff vector)
open WhirNativeFractionPbsRun (result rotations)
open WhirPbsRelation (Claim)
open WhirHonestGateLayout (wiring)
open WhirHonestNativeGates (publicDigits)
open WhirPbsHonest (honest)
open WhirPbsCompiler (compile)
noncomputable section

variable {n m k : ℕ} (a : Memory) (z : K)

theorem weighted (xs : List (Linear m)) (off : ℕ) :
    ∑ i : Fin xs.length, z^(off+i.val+1) * eval a (xs.get i).row.aux =
      z^(off+1) * poly z (xs.map (coeff a)) := by
  have eq : xs.map (coeff a) = List.ofFn (fun i => coeff a (xs.get i)) := by
    rw [← Function.comp_def,← List.map_ofFn,List.ofFn_get]
  rw [eq,WhirNativeFractionPbsPower.poly_ofFn,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,← pow_add,show off+i.val+1 = off+1+i.val by omega]
  rfl

variable {br ks : Setup} (j : Job br ks n m k) (s : Space j) (l r : Mask)
    (u : Lift j.layout.plan.left j.layout.left.data)
    (v : Lift j.layout.plan.right j.layout.right.data)

def region (b : Block m) (fit : (rightSlot j s).val + 1 + b.rows.length ≤ n)
    (c : Circuit n m k) :=
  ∑ i, z^((pos j s b fit i).val+1) * eval a (c.equations (pos j s b fit i)).aux

theorem written (b : Block m) (fit : (rightSlot j s).val + 1 + b.rows.length ≤ n) :
    region a z j s b fit (place j s l r u v b fit) =
      z^((rightSlot j s).val+2) * poly z (vector a b) := by
  unfold region
  simp only [at_position]
  exact weighted a z b.rows _

variable (start : ℕ) (x : Claim) (w : Memory)
local notation "B" => compile x (honest x w (wiring start x (publicDigits m x.n)))
def native (z : K) (es : List ℕ) := z^262332 * result z 1024 728 es

theorem registered (fit : (rightSlot j s).val + 1 + (B).rows.length ≤ n)
    (offset : (rightSlot j s).val = 262330) (width : x.n = 1024) (count : x.d = 728) :
    region a z j s B fit (place j s l r u v B fit) = native z (rotations x) * pad a 0 := by
  rw [written,WhirNativeFractionPbsPublic.masked _ _ _ _ _ (by omega),offset,← mul_assoc,
    width,count]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionPbsCharge
