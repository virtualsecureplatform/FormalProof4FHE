module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeCommitTree
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeBorrow
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePath
public import FormalProof4FHE.HasteBoots.HayateSwitchFullTree

@[expose] public section
/-! Cell representations for a flat Merkle tree and its disjoint slices.
A borrow records its base and length in the caller's vector. A parallel
collection must return a value at every enumerated index. -/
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
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

inductive Data where
  | digest (d : Digest)
  | bytes (xs : Bytes)
  | slice (slot start len : ℕ)

abbrev V := Cell Data
abbrev Action := ℕ → List V → Option V
abbrev VM := Machine Data Unit
abbrev Frame := Entry Data Unit
abbrev Store := ℕ → V

def rawDigest (d : Digest) : V := .custom (.digest d)
def bytes (xs : Bytes) : V := .custom (.bytes xs)
def fields (xs : List V) : V := .data 0 (fun i => xs[i]?.getD .empty)
def single (v : V) := fields [v]
def digest (d : Digest) : V := single (rawDigest d)

def crop (n : ℕ) (f : Store) : Store := fun i => if i < n then f i else .empty
def array (n : ℕ) (f : Store) : V := .vector n (crop n f)

def collect (n : ℕ) (f : ℕ → Option V) : Option V :=
  if ∀ i, i < n → (f i).isSome then
    some (array n (fun i => (f i).getD .empty))
  else none

theorem crop_eq {n i : ℕ} (f : Store) (h : i < n) : crop n f i = f i := ite_eq_left h

theorem array_congr {n : ℕ} {f g : Store} (h : ∀ i, i < n → f i = g i) :
    array n f = array n g := by
  unfold array crop
  congr 1
  funext i
  split
  · exact h _ ‹_›
  · rfl

theorem collect_eq {n : ℕ} {f : ℕ → Option V} {g : Store}
    (ok : ∀ i, i < n → f i = some (g i)) :
    collect n f = some (array n g) := by
  have total : ∀ i, i < n → (f i).isSome := by
    intro i hi
    rw [ok i hi]
    rfl
  rw [collect,ite_eq_left total]
  apply congrArg some
  apply array_congr
  intro i hi
  rw [ok i hi]
  rfl

def slice (f : Store) (start len : ℕ) := array len (fun i => f (start+i))
def copy (dst : Store) (start len : ℕ) (src : Store) : Store := fun i =>
  if start ≤ i ∧ i < start + len then src (i-start) else dst i

theorem copy_inside {start len i : ℕ} (dst src : Store) (hi : i < len) :
    copy dst start len src (start+i) = src i := by
  simp [copy,hi]

theorem copy_before {start i : ℕ} (dst src : Store) (len : ℕ) (lt : i < start) :
    copy dst start len src i = dst i := by
  rw [copy,ite_eq_right (by omega)]

def zeros : V := single (.vector 64 (fun _ => .word 0))
def pad := Code.evaluate (Code.plain (fun _ _ => none)) Code.treeDefault 1 ([] : List V)

theorem pad_eq : pad = some zeros := by
  unfold zeros single fields
  apply congrArg some
  refine congrArg (Cell.data 0) ?_
  funext i
  cases i <;> rfl

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
