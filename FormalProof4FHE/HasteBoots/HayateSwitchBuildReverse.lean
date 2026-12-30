module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildRoot
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePrimeInit

@[expose] public section
/-! The same bit reversal is used by the twiddle loop and by
the map closure that builds the stored reverse-index vector. -/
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

def reverseVM : VM :=
  ⟨number,fun i xs m =>
    match i,xs with
    | 466,[.word x] => some (.word (BitVec.ofNat 64 x).reverse.toNat,m)
    | _,_ => none⟩

def reverse (d x : V) := Code.evaluate reverseVM Code.bitReverse 2 [d,x]

theorem reverse_eq (d x : ℕ) (lo : 0 < d) (hi : d ≤ 64) :
    reverse (.word d) (.word x) = some (.word (word d x)) := by
  change some (Cell.word ((BitVec.ofNat 64 x).reverse.toNat >>>
    (((64+2^64-d)%2^64)%64))) = _
  have addr : 64+2^64-d = (64-d)+2^64 := by omega
  rw [addr,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : 64-d < 2^64),
    Nat.mod_eq_of_lt (by omega : 64-d < 64),word,BitVec.toNat_ushiftRight]

def reverseOp : Action
  | 935,[d,x] => reverse d x
  | _,_ => none

def index (f : V) (i : ℕ) :=
  Code.evaluate (Code.plain reverseOp) Code.reverseIndex 2 [f,fields [.word i]]

theorem index_eq (d i : ℕ) (lo : 0 < d) (hi : d ≤ 64) :
    index (fields [.word d]) i = some (.word (word d i)) := by
  let vm := Code.plain reverseOp
  let xs := [fields [.word d],fields [.word i]]
  let m := Code.before vm Code.reverseIndex 0 xs ()
  have h : Code.invoke vm Code.reverseIndex 1 xs () =
      Code.resume 0 2 ((reverse (.word d) (.word i)).map (·,m)) := rfl
  rw [index,Code.evaluate,Code.eval,Code.invoke_add _ _ 1 1,h,reverse_eq _ _ lo hi]
  rfl

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
