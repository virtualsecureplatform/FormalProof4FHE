module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildReverse

@[expose] public section
/-! Iterate the release map closure on every element of the
zero-based range collected into the reverse_lsbs field. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Build
open NativeFields (goldilocksModulus)
open ConcreteNTTLimbArithmetic (radix Limb)
open ConcreteNTTU256Mul64 (Word multiply)
open ConcreteNTTU256Mul128 (Wide)
open ConcreteNTTDiv64Initialization (State)
open Source.Code (Entry Path Total)

open ConcreteNTTBitReverse (word)

def vector (xs : List V) : V := .vector xs.length (fun i => xs[i]?.getD .empty)
def indices (xs : Array ℕ) := vector (xs.toList.map Cell.word)

def mapped (r f : V) : Option V :=
  match r.field 0,r.field 1 with
  | .word 0,.word n => some (.pair (.word n) (fields [f.field 0]))
  | _,_ => none

def collect (v : V) : Option V := do
  let .word n := v.field 0 | none
  ((List.range n).mapM (index (v.field 1))).map vector

attribute [local irreducible] index

theorem all_indices (d : ℕ) (lo : 0 < d) (hi : d ≤ 64) (xs : List ℕ) :
    xs.mapM (index (fields [.word d])) = some ((xs.map (word d)).map Cell.word) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.mapM_cons,index_eq _ _ lo hi,ih]
    rfl

theorem collect_eq (d n : ℕ) (lo : 0 < d) (hi : d ≤ 64) :
    collect (.pair (.word n) (fields [.word d])) =
      some (indices ((List.range n).map (word d)).toArray) := by
  change ((List.range n).mapM (index (fields [.word d]))).map vector = _
  rw [all_indices _ lo hi,indices,List.toList_toArray,Option.map_some]

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
