module
public import FormalProof4FHE.HasteBoots.HayatePackedColumns

@[expose] public section
/-!
# Protocol 16 endpoint and continuity residuals

The successor wraps at 1024. The shift equation subtracts the
initial accumulator at the wrap and adds the final accumulator
at row 727. The 727 active transitions need neither correction.
The endpoint tracks retain the coefficient and half coordinates.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackedContinuity

open HayateAffine (literal)
open HayatePackedSource (replace compile)
open HayatePackedOrder (small large rounds halves)
open HayatePackedBlindKey (Key pub)
open HayatePackedColumns (state free_value free_state stored)
open HayateLocations (count)
open HayateGate (Padded Round slot start)
open HayateTransform (Index Pair)
open HayateMainMap (Term value)
open HayateNative (accTrack)
open HayateMatrix (Source)
open Protocol13NoPowSecurity (GoldPbsInstance)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {k : ℕ} (g : Fin k) (st : GoldPbsInstance) (acc : Pair)

def next (j : Padded) : Padded := ⟨(j.val+1)%1024,by omega⟩

theorem transition (j : Fin 727) : next (slot j.castSucc) = slot j.succ := by
  apply Fin.ext
  simp only [next,slot,Fin.val_castSucc,Fin.val_succ]
  omega

theorem wrap : next (Fin.last 1023) = 0 := rfl

def output (j : Padded) (b : Bool) (i : Index) :=
  state g j b i + value .fused g j b i

def difference (b : Bool) (j : Padded) (i : Index) : Term .fused k :=
  state g (next j) b i - output g j b i -
    ((if j.val = 1023 then literal (start st b i) else 0) -
     (if j.val = 727 then literal (acc b i) else 0))

def residual : ∀ t, Source (count .fused k) 18 (accTrack t).vars
  | 0 => compile (n := 8) (halves fun b i => state g (slot 0) b i - literal (start st b i))
  | 1 => compile (n := 8) (halves fun b i =>
      output g (slot (Fin.last 727)) b i - literal (acc b i))
  | 2 => compile (n := 18) (rounds (difference g st acc))

variable (bk : Key) (b : Bool) (i : Index)

theorem first : HayateAffine.zero (pub .fused k bk) (residual g st acc 0)
    (HayateRotationMap.stored g 0 b i) (literal (start st b i)) := by
  rw [residual]
  apply HayatePackedSource.residual _ _ (small (b,i))
  simp only [HayatePackedOrder.half,map_sub,free_state,HayatePackedSource.const]
  rw [stored]

theorem last : HayateAffine.zero (pub .fused k bk) (residual g st acc 1)
    (HayateRotationMap.stored g (Fin.last 727) b i + value .fused g (slot (Fin.last 727)) b i)
    (literal (acc b i)) := by
  rw [residual]
  apply HayatePackedSource.residual _ _ (small (b,i))
  simp only [HayatePackedOrder.half,output,map_sub,map_add,free_state,free_value,
    HayatePackedSource.const]
  rw [stored]

theorem advance (j : Fin 727) : HayateAffine.zero (pub .fused k bk) (residual g st acc 2)
    (HayateRotationMap.stored g j.succ b i)
    (HayateRotationMap.stored g j.castSucc b i + value .fused g (slot j.castSucc) b i) := by
  rw [residual]
  apply HayatePackedSource.residual _ _ (large (b,slot j.castSucc,i))
  have no : (slot j.castSucc).val ≠ 1023 := by simp only [slot,Fin.val_castSucc]; omega
  have mid : (slot j.castSucc).val ≠ 727 := by simp only [slot,Fin.val_castSucc]; omega
  simp only [HayatePackedOrder.row,difference,transition,output,ite_eq_right no,ite_eq_right mid,
    sub_zero,map_sub,map_add,free_state,free_value]
  rw [stored,stored]

end
end FormalProof4FHE.HasteBoots.HayatePackedContinuity
