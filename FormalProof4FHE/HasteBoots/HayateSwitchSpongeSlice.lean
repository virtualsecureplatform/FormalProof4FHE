module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeKernel

@[expose] public section
/-! Slices of a mutable byte array are represented by the original
slot, row and checked interval. Copying requires both a valid
destination and equal lengths, and preserves all other rows. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Source.Code (Entry Path Total)
namespace Sponge
variable {W : Type}

def region (k : ℕ) (v : V W) (i a b : ℕ) : Option (V W) := do
  let .vector n f := v | none
  if i < n then
    let .vector m _ := f i | none
    if a ≤ b ∧ b ≤ m then some (.custom (.portion k i a (b-a))) else none
  else none

def index (k : ℕ) (v : V W) (i : ℕ) (r : V W) : Option (V W) := do
  let .word a := r.field 0 | none
  let .word b := r.field 1 | none
  region k v i a b

theorem region_eq {n m i a b : ℕ} (k : ℕ) (g : Grid W) (hi : i < n)
    (lo : a ≤ b) (up : b ≤ m) :
    region k (grid n m g) i a b = some (.custom (.portion k i a (b-a))) := by
  simp [region,grid,hi,lo,up]

def patch (g : Grid W) (i a len : ℕ) (f : Store W) : Grid W := fun j u =>
  if j = i ∧ a ≤ u ∧ u < a+len then f (u-a) else g j u

def copy (v : V W) (i a len : ℕ) (src : V W) : Option (V W) := do
  let .vector n g := v | none
  let .vector d f := src | none
  if i < n then
    let .vector m old := g i | none
    if d = len ∧ a+len ≤ m then
      let out := fun j => if a ≤ j ∧ j < a+len then f (j-a) else old j
      some (.vector n (put g i (.vector m out)))
    else none
  else none

theorem copy_eq {n m i a len : ℕ} (g : Grid W) (f : Store W)
    (hi : i < n) (bound : a+len ≤ m) :
    copy (grid n m g) i a len (.vector len f) = some (grid n m (patch g i a len f)) := by
  simp only [copy,grid,hi,ite_true,bound,and_self]
  apply congrArg some
  apply congrArg (Cell.vector n)
  unfold patch
  funext j
  by_cases h : j = i
  · subst j
    simp only [put,ite_true,true_and]
  · simp [put,h]

def copyTo (k i a len : ℕ) (src : V W) (m : Mem W) : Answer W :=
  (copy (m.slots k) i a len src).map fun v => (.empty,m.write k v)

theorem patch_same {a len r : ℕ} (g : Grid W) (f : Store W) (i : ℕ) (hr : r < len) :
    patch g i a len f i (a+r) = f r := by
  simp [patch,hr]

theorem patch_other {i j a len r : ℕ} (g : Grid W) (f : Store W)
    (outside : j ≠ i ∨ r < a ∨ a+len ≤ r) :
    patch g i a len f j r = g j r := by
  rw [patch,ite_eq_right (by omega)]

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
