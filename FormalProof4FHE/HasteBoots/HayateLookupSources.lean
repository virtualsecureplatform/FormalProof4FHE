module
public import FormalProof4FHE.HasteBoots.HayateLookupRequests

@[expose] public section
/-!
# Native lookup sources in terms of the committed coefficient rows

Rotation stacks the gates above the ten polynomial bits, and
switching stacks them above the eleven coefficient bits. Missing
gates and logical zero rows contribute zero to every source.
-/
namespace FormalProof4FHE.HasteBoots.HayateLookupSources

open WhirMultiProof (Raw baseValue)
open HayateRadix (p)
open HayateBase (up)
open HayateGoldSix (K)
open HayateCandidates (Row)
open HayateLookupTables (Table lo hi guard first middle last raw)
open HayateMultiplicity (Request Plan)
open HayateBundles (Tuple)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000

variable {s j r : ℕ} {I : Type}
open HayateLookupRequests (Sources Spec plan main key digit flag)
open HayateLocations (Version count keyCount mainRow perGate side keyDigit borrow)
open HayateStack (stack)
open HayateSparse (Trace)
variable {k e : ℕ}

def rotationAddr (v : Version) (gate : Fin k) (i : Fin 18) (a : Fin 3) : Fin (count v k) :=
  if h : i.val < 16 then
    mainRow v gate ⟨3*i.val+a.val,by cases v <;> simp only [perGate] <;> omega⟩
  else HayateLocations.flagRow v gate ⟨3*(i.val-16)+a.val,by omega⟩

def switchAddr (v : Version) (gate : Fin k) (i : Fin 25) : Fin (keyCount k) :=
  if h : i.val < 13 then keyDigit gate ⟨i.val,h⟩ else borrow v gate ⟨i.val-13,by omega⟩

theorem digit_addr (v : Version) (gate : Fin k) (b : Bool) (j : Fin 8) (a : Fin 3) :
    rotationAddr v gate (digit (finTwoEquiv.symm b) j) a =
      HayateLocations.digit v gate b j a := by
  have h : (digit (finTwoEquiv.symm b) j).val < 16 := by
    simp only [digit]
    omega
  rw [rotationAddr,dite_eq_left h]
  cases b <;> rfl

theorem flag_addr (v : Version) (gate : Fin k) (b : Bool) (a : Fin 3) :
    rotationAddr v gate (flag (finTwoEquiv.symm b)) a = HayateLocations.flag v gate b a := by
  have h : ¬ (flag (finTwoEquiv.symm b)).val < 16 := by
    simp only [flag]
    omega
  rw [rotationAddr,dite_eq_right h]
  cases b <;> rfl

theorem limb_addr (v : Version) (gate : Fin k) (j : Fin 13) :
    switchAddr v gate ⟨j.val,by omega⟩ = keyDigit gate j := by
  simp [switchAddr,j.isLt]

theorem borrow_addr (v : Version) (gate : Fin k) (j : Fin 12) :
    switchAddr v gate ⟨13+j.val,by omega⟩ = borrow v gate j := by
  simp [switchAddr]

def half (v : Version) (i : Fin 18) (u : Tuple (count v k)) (gate : ℕ) : Row := fun z =>
  if g : gate < k then
    if z/2^18 < 8 then
      if a : (z/2^18)%4 < 3 then
        Trace.rows (d := 18) u (rotationAddr v ⟨gate,g⟩ i ⟨(z/2^18)%4,a⟩) (z%2^18)
      else 0
    else 0
  else 0

def switching (v : Version) (i : Fin 25) (u : Tuple (keyCount k)) (gate : ℕ) : Row := fun z =>
  if g : gate < k then
    if z < 2^11 then Trace.rows (d := 11) u (switchAddr v ⟨gate,g⟩ i) z else 0
  else 0

def rotation (v : Version) (k e : ℕ) : Sources 18 (Tuple (count v k)) :=
  fun i u => stack 10 e (half v i u)

def switched (v : Version) (k e : ℕ) : Sources 25 (Tuple (keyCount k)) :=
  fun i u => stack 11 e (switching v i u)

def rotationPlan (v : Version) (k e : ℕ) := plan main (rotation v k e) (by decide)
def switchingPlan (v : Version) (k e : ℕ) := plan key (switched v k e) (by decide)

theorem rotated {v : Version} (u : Tuple (count v k)) (i : Fin 18)
    {z : ℕ} (gate : Fin k) (a : Fin 3) {l : ℕ}
    (pos : HayateLocations.Located (HayateStack.roundOuter e) 18 z gate.val a.val l) :
    rotation v k e i u z = Trace.rows (d := 18) u (rotationAddr v gate i a) l := by
  change (stack (HayateStack.roundOuter e).split (HayateStack.roundOuter e).gates _ z) = _
  rw [stack,pos.which,pos.localIndex,half,dite_eq_left gate.isLt]
  rw [Nat.mul_add_div (by positivity),Nat.div_eq_of_lt pos.fits,add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt pos.fits,Nat.mod_eq_of_lt (show a.val < 4 by omega),
    ite_eq_left (show a.val < 8 by omega),dite_eq_left a.isLt]

theorem read_key {v : Version} (u : Tuple (keyCount k)) (i : Fin 25)
    {z : ℕ} (gate : Fin k) {l : ℕ}
    (pos : HayateLocations.Located (HayateStack.switching e) 11 z gate.val 0 l) :
    switched v k e i u z = Trace.rows (d := 11) u (switchAddr v gate i) l := by
  change (stack (HayateStack.switching e).split (HayateStack.switching e).gates _ z) = _
  rw [stack,pos.which,pos.localIndex,switching,dite_eq_left gate.isLt,Nat.mul_zero,Nat.zero_add,
    ite_eq_left pos.fits]

end
end FormalProof4FHE.HasteBoots.HayateLookupSources
