module
public import FormalProof4FHE.HasteBoots.HayatePackedRotation
public import FormalProof4FHE.HasteBoots.HayatePackedContinuity

@[expose] public section
/-!
# Protocol 16 monomial product and rotation certificate

For each coefficient, the product of the transformed state and
public monomial must equal the sum of the transformed state and
the transformed difference. This is a single width-eight product
per gate, independent of the endpoint and continuity checks.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackedFused

open HayateAffine (literal transform)
open HayatePackedSource (Cells)
open HayatePackedOrder (large rounds)
open HayatePackedBlindKey (Key pub)
open HayatePackedColumns (joined state free_join free_state)
open HayatePackedContinuity (residual first last advance)
open HayateLocations (count)
open HayateGate (Round slot plan)
open HayateTransform (Index Pair shift)
open HayateMainMap (delta)
open HayateRotationMap (stored)
open HayateRegistry (Registry)
open HayateNative (Product FusedGate)
open Protocol13NoPowSecurity (GoldPbsInstance)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000

variable {k : ℕ} (g : Fin k) (st : GoldPbsInstance)

def left : Cells (count .fused k) 18 18 :=
  rounds fun b j => transform (state g j b)

def right (k : ℕ) (st : GoldPbsInstance) : Cells (count .fused k) 18 18 :=
  rounds fun _ j i => if h : j.val < 728 then
    literal (shift (plan st ⟨j.val,h⟩) i) else 0

def target : Cells (count .fused k) 18 18 :=
  rounds fun b j i => transform (state g j b) i + transform (joined .fused g j b) i

def tables := HayatePackedFactors.product (n := 17) (left g) (right k st) (target g)

theorem cell (a : Product (count .fused k) 18 17) (eq : a.tables = tables g st)
    (j : Round) (b : Bool) (i : Index) :
    HayateAffine.product (pub .fused k st.key.blind) a
      (transform (stored g j b) i) (literal (shift (plan st j) i))
      (transform (stored g j b) i + transform (delta .fused g j b) i) := by
  unfold tables at eq
  apply HayatePackedFactors.single _ _ _ _ _ eq (large (b,slot j,i))
  · simp only [left,HayatePackedOrder.row,HayatePackedSource.ntt,free_state]
    rw [HayatePackedColumns.stored]
  · simp only [right,HayatePackedOrder.row,slot,j.isLt,↓reduceDIte,Fin.eta,HayatePackedSource.const]
  simp only [target,HayatePackedOrder.row,map_add,HayatePackedSource.ntt,free_state,free_join]
  rw [HayatePackedColumns.stored,HayatePackedColumns.join]

theorem layout {d e : ℕ} (limit : k+1 ≤ 1024) (g : Fin (k+1)) (acc : Pair)
    (s : Registry (count .fused (k+1)) 18 d 17 (20+e))
    (digits : HayateMapping.Main .fused g s) (a : FusedGate (count .fused (k+1)))
    (tests : a.residual = residual g st acc) (eq : a.mono.tables = tables g st) :
    HayateRotationMap.Fused (pub .fused (k+1) st.key.blind)
      (HayatePackedRotation.product .fused limit) s a g st acc := by
  refine ⟨HayatePackedRotation.common _ _ _ _ _ digits,?_,?_,?_,cell g st a.mono eq⟩
  · rw [tests]
    exact first _ _ _ _
  · rw [tests]
    exact last _ _ _ _
  rw [tests]
  exact fun j b i => advance _ _ _ _ b i j

end
end FormalProof4FHE.HasteBoots.HayatePackedFused
