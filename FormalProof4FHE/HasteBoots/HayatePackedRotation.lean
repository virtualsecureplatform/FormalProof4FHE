module
public import FormalProof4FHE.HasteBoots.HayatePackedColumns

@[expose] public section
/-!
# Rotation product for every gate, including the stored tail

Each of the sixteen digit factors uses its own half and byte
and is duplicated across the two output halves. The right-hand
factors read the shared key directly in the NTT domain.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackedRotation

open HayateAffine (literal variableAt transform)
open HayatePackedSource (Cells replace)
open HayatePackedOrder (rounds large)
open HayatePackedBlindKey (Key pub part fixed)
open HayatePackedColumns (digit free_digit free_value active)
open HayateLocations (Version count publicKey)
open HayateProjection (halves)
open HayateGate (Round Padded slot)
open HayateTransform (Index ntt)
open HayateMainMap (Term value byte)
open HayateHadamard (Data)
open HayateRegistry (Registry)
open Protocol13NoPowSecurity (GoldPbsInstance)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {k : ℕ} (v : Version)

def left (g : Fin k) (h : Fin 16) : Cells (count v k) 18 18 :=
  rounds fun _ j => transform (digit v g j (halves.symm h).1 (halves.symm h).2)

def keyValue (v : Version) (k : ℕ) (h : Fin 16) (b : Bool) (j : Padded) (i : Index) :
    Term v k :=
  if hj : j.val < 768 then variableAt
    (publicKey v b k (halves.symm h).1 (halves.symm h).2 (part j hj)) (HayateLocations.inner j i)
  else 0

def right (k : ℕ) (h : Fin 16) : Cells (count v k) 18 18 := rounds (keyValue v k h)

def target (g : Fin k) : Cells (count v k) 18 18 :=
  rounds fun b j => transform (value v g j b)

def product (size : k+1 ≤ 1024) : Data (count v (k+1)) 18 17 16 k :=
  HayatePackedFactors.sum size (left v) (right v _) (target v)

theorem key_cell (k : ℕ) (bk : Key) (h : Fin 16) (b : Bool) (j : Padded) (i : Index) :
    replace (pub v k bk) (keyValue v k h b j i) =
      if hj : j.val < 728 then
        literal (ntt (bk ⟨j.val,hj⟩ (halves.symm h).1 (halves.symm h).2 b) i)
      else 0 := by
  have z : (literal 0 : Term v k) = 0 := by funext x; simp [literal]
  unfold keyValue
  split
  · rw [fixed]
    split <;> first | rfl | exact z
  · next h => rw [map_zero,dite_eq_right (by omega)]

variable (size : k+1 ≤ 1024) (bk : Key) (g : Fin (k+1)) (b : Bool) (i : Index)

theorem cell (j : Round) :
    HayateAffine.sum (pub v (k+1) bk) (product v size) g
      (fun h => transform (byte v g j (halves.symm h).1 (halves.symm h).2) i)
      (fun h => literal (ntt (bk j (halves.symm h).1 (halves.symm h).2 b) i))
      (transform (value v g (slot j) b) i) := by
  apply HayatePackedFactors.shared _ _ _ _ _ _ (large (b,slot j,i))
  · intro h
    simp only [left,HayatePackedOrder.row,HayatePackedSource.ntt,free_digit]
    rw [active]
  · intro h
    simp only [right,HayatePackedOrder.row,key_cell,slot,j.isLt,↓reduceDIte,Fin.eta]
  simp only [target,HayatePackedOrder.row,HayatePackedSource.ntt,free_value]

theorem padding :
    HayateMainMap.PaddedTail (v := v) (pub v (k+1) bk) (product v size) g := by
  intro j hj _ b i
  refine ⟨fun h => replace (pub v (k+1) bk) (left v g h (large (b,j,i))),?_⟩
  apply HayatePackedFactors.shared _ _ _ _ _ _ (large (b,j,i))
  · intro h; rfl
  · intro h
    simp only [right,HayatePackedOrder.row,key_cell,dite_eq_right (Nat.not_lt.mpr hj)]
  simp only [target,HayatePackedOrder.row,HayatePackedSource.ntt,free_value]

theorem common {d e : ℕ} (st : GoldPbsInstance)
    (s : Registry (count v (k+1)) 18 d 17 (20+e)) (digits : HayateMapping.Main v g s) :
    HayateMainMap.Common (v := v) (pub v (k+1) st.key.blind) (product v size) s g st :=
  ⟨digits,fun j b i => cell v size _ g b i j⟩

end
end FormalProof4FHE.HasteBoots.HayatePackedRotation
