module
public import FormalProof4FHE.HasteBoots.HayatePackedBlindKey
public import FormalProof4FHE.HasteBoots.HayateRotationMap

@[expose] public section
/-!
# Coefficients outside the public key interval

Column reads use all 768 stored rows. The last 256 logical
rotations select the zero block. A digit table repeats on the
two halves, whereas a product and the accumulator do not.
-/
namespace FormalProof4FHE.HasteBoots.HayatePackedColumns

open HayateRadix (F)
open HayateAffine (literal variableAt)
open HayatePackedSource (replace)
open HayatePackedPublic (main)
open HayatePackedBlindKey (Key part pub words)
open HayateLocations (Version count side side_le perGate mainRow)
open HayateGate (Round Padded slot)
open HayateTransform (Index)
open HayateMainMap (Term value byte delta)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {k : ℕ} (v : Version) (g : Fin k) (bk : Key)

def digit (j : Padded) (b : Bool) (h : Fin 8) (i : Index) : Term v k :=
  if w : j.val < 768 then
    variableAt (HayateLocations.digit v g b h (part j w)) (HayateLocations.inner j i)
  else 0

def joined (j : Padded) (b : Bool) (i : Index) : Term v k :=
  ∑ h : Fin 8, ((256 : ℕ) : F)^h.val • digit v g j b h i

def state (j : Padded) (b : Bool) (i : Index) : Term .fused k :=
  if w : j.val < 768 then
    variableAt (HayateLocations.accumulator g b (part j w)) (HayateLocations.inner j i)
  else 0

theorem active (j : Round) (b : Bool) (h : Fin 8) :
    digit v g (slot j) b h = byte v g j b h := by
  funext i
  rw [digit,dite_eq_left (show (slot j).val < 768 by simp only [slot]; omega)]
  rfl

theorem join (j : Round) (b : Bool) : joined v g (slot j) b = delta v g j b := by
  funext i
  simp only [joined,active,delta]

theorem stored (j : Round) (b : Bool) :
    state g (slot j) b = HayateRotationMap.stored g j b := by
  funext i
  rw [state,dite_eq_left (show (slot j).val < 768 by simp only [slot]; omega)]
  rfl

theorem absent (j : Padded) (hj : 768 ≤ j.val) (b : Bool) (h : Fin 8) (i : Index) :
    digit v g j b h i = 0 ∧ value v g j b i = 0 ∧ state g j b i = 0 := by
  simp only [digit,value,state,dite_eq_right (Nat.not_lt.mpr hj),and_self]

theorem interval (b : Bool) (h : Fin 8) (a : Fin 3) :
    (HayateLocations.digit v g b h a).val < (main v k).start ∧
    (HayateLocations.product v g b a).val < (main v k).start ∧
    (HayateLocations.accumulator g b a).val < (main .fused k).start := by
  have := side_le b
  cases v <;>
    simp [HayateLocations.digit,HayateLocations.product,HayateLocations.accumulator,
      mainRow,main,perGate] <;> split_ifs <;> omega

theorem borrow (b : Bool) (a : Fin 3) :
    pub v k bk (HayateLocations.flag v g b a) = none := by
  have := side_le b
  apply (main v k).outside
  cases v <;> simp [HayateLocations.flag,HayateLocations.flagRow,mainRow,main,perGate] <;>
    (first | omega | split_ifs <;> dsimp only <;> omega)

@[simp] theorem free_digit (j : Padded) (b : Bool) (h : Fin 8) (i : Index) :
    replace (pub v k bk) (digit v g j b h i) = digit v g j b h i := by
  unfold digit
  split
  · exact (main v k).free _ _ _ (.inl (interval v g b h _).1)
  exact map_zero _

@[simp] theorem free_value (j : Padded) (b : Bool) (i : Index) :
    replace (pub v k bk) (value v g j b i) = value v g j b i := by
  unfold value
  split
  · exact (main v k).free _ _ _ (.inl (interval v g b 0 _).2.1)
  exact map_zero _

@[simp] theorem free_state (j : Padded) (b : Bool) (i : Index) :
    replace (pub .fused k bk) (state g j b i) = state g j b i := by
  unfold state
  split
  · exact (main .fused k).free _ _ _ (.inl (interval .fused g b 0 _).2.2)
  exact map_zero _

@[simp] theorem free_join (j : Padded) (b : Bool) (i : Index) :
    replace (pub v k bk) (joined v g j b i) = joined v g j b i := by
  simp only [joined,map_sum,map_smul,free_digit]

end
end FormalProof4FHE.HasteBoots.HayatePackedColumns
