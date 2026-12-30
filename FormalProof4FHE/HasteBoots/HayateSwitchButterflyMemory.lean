module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeNativePair
public import FormalProof4FHE.HasteBoots.HayateSwitchNativeForward
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedSum
public import FormalProof4FHE.HasteBoots.HayateSwitchDifPair

@[expose] public section
/-! The two halves of a serial DIF transform are separate mutable
slices. A pointer increment uses the eight-word stride of __m512i.
Check the entire load or store footprint before accessing the row. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Butterfly
open NativeFields NativeFieldRepresentation HayateGoldSix.Simd
open Packed (E V single)
open Native (Seq)
open Source.Code (Entry Path)
open Dif.Buffers (both start invoke)

abbrev Frame := Entry Reg Unit
abbrev M := Locals Reg Unit
abbrev VM := Machine Reg Unit
abbrev Op := U → U → U

def cells (x : Seq) : ℕ → V := fun j => single (x j)
def array (n : ℕ) (x : Seq) : V := .vector n (cells x)
def read (get : ℕ → V) : Seq := fun j =>
  match get j with
  | .custom r => r 0
  | _ => 0

theorem read_cells (x : Seq) : read (cells x) = x := rfl

def block (x : Seq) (i : ℕ) : Reg := fun k => x (i*8+k.val)

def replace (x : Seq) (i : ℕ) (r : Reg) : Seq := fun j =>
  if i*8 ≤ j ∧ j < i*8+8 then r ⟨(j-i*8)%8,Nat.mod_lt _ (by decide)⟩ else x j

def load (v : V) (i : ℕ) : Option V :=
  match v with
  | .vector n get =>
    if i*8+8 ≤ n then some (.custom (block (read get) i)) else none
  | _ => none

def store (v : V) (i : ℕ) (r : Reg) : Option V :=
  match v with
  | .vector n get =>
    if i*8+8 ≤ n then some (array n (replace (read get) i r)) else none
  | _ => none

def result (op : Op) (x y : Seq) : Seq := fun j => op (x j) (y j)

def changed (op : Op) (old x y : Seq) (i : ℕ) : Seq := fun j =>
  if j < i*8 then result op x y j else old j

theorem initial (op : Op) (old x y : Seq) : changed op old x y 0 = old :=
  funext fun j => ite_eq_right (Nat.not_lt_zero j)

theorem lane (op : Op) (old x y : Seq) (i : ℕ) :
    block (changed op old x y i) i = block old i := by
  funext k
  rw [block,changed,ite_eq_right (by omega)]
  rfl

theorem update (op : Op) (old x y : Seq) (i : ℕ) :
    replace (changed op old x y i) i (zip op (block x i) (block y i)) =
      changed op old x y (i+1) := by
  funext j
  by_cases h : i*8 ≤ j ∧ j < i*8+8
  · have at_j : i*8+(j-i*8)%8 = j := by omega
    simp only [replace,ite_eq_left h,zip,block,at_j,changed,ite_eq_left (show j < (i+1)*8 by omega),result]
  · simp only [replace,ite_eq_right h,changed,show j < (i+1)*8 ↔ j < i*8 by omega]

theorem load_eq (op : Op) (old x y : Seq) {n i : ℕ} (fit : i*8+8 ≤ n) :
    load (array n (changed op old x y i)) i = some (.custom (block old i)) := by
  rw [array,load,ite_eq_left fit,read_cells,lane]

theorem store_eq (op : Op) (old x y : Seq) {n i : ℕ} (fit : i*8+8 ≤ n) :
    store (array n (changed op old x y i)) i (zip op (block x i) (block y i)) =
      some (array n (changed op old x y (i+1))) := by
  rw [array,store,ite_eq_left fit,read_cells,update]

end Butterfly
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
