module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSchedule
public import FormalProof4FHE.HasteBoots.HayateRustUllbcInventory

@[expose] public section
/-!
# Kernel examples for moves, references, storage lifetime and release arithmetic
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcExamples

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcStore (write)
open HayateRustUllbcMove (takeAll)
open HayateRustUllbcRvalue (word calculate borrow cast)
open HayateRustUllbcSchedule (run schedule)
open HayateRustUllbcEval (unary)
open HayateRustSource (releaseLayout)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024


private def sample : Heap
  | .localSlot 1 | .localSlot 2 => .pointer (.root (.allocation 0)) none
  | .localSlot 3 => .bits 13
  | .localSlot 4 => .pointer (.root (.allocation 1)) (some 2)
  | .localSlot 5 => .bits 2
  | .allocation 0 => .data 9 (some 1) [.bits 11,.bits 12]
  | .allocation 1 => .array [.bits 7,.bits 8,.bits 9]
  | .global 1 => .bits 10
  | _ => .vacant

private def part (s k : Nat) (v : Nat := 1) :=
  Place.field (.deref (.slot s 0) 1) (.adt 9 (some v)) k 2

private def peek (mem : Heap) (p : Place) := (read mem p).bind Datum.bits?

private def element (n : Nat) : Place :=
  .index (.deref (.slot 4 3) 4) (.fixed n 5) 6

example : (write sample (part 1 1) (.bits 42)).bind
    (fun mem => peek mem (part 2 1)) = some 42 := by decide +kernel
example : (write sample (part 1 1) (.bits 42)).bind
    (fun mem => peek mem (part 2 0)) = some 11 := by decide +kernel
example : (write sample (.global 1 0) (.bits 15)).isNone = true := by decide +kernel
example : peek sample (part 2 1 0) = none := by decide +kernel
example : peek sample (part 2 2) = none := by decide +kernel
example : peek sample (element 1) = some 8 := by decide +kernel
example : peek sample (element 2) = none := by decide +kernel
example : (borrow sample (.deref (.slot 4 3) 4) (.lit (.uint .usize 3) 5)).isNone =
    true := by decide +kernel

example : (takeAll sample [.move (part 1 0),.copy (part 2 0)]).isNone =
    true := by decide +kernel
example : (takeAll sample [.move (part 1 0),.copy (part 2 1)]).isSome =
    true := by decide +kernel
example : (takeAll sample [.copy (part 1 0),.move (part 2 0)]).isSome =
    true := by decide +kernel
private def copyThird := Step.assign (.slot 0 5) (.use (.copy (.slot 3 5)) true)

example : (run sample (schedule [.dead 3,copyThird])).isNone = true := by decide +kernel
example : (run sample (schedule [.live 3,copyThird])).isNone = true := by decide +kernel
example : (run sample (schedule [.mention (.slot 3 5),copyThird,.dead 3])).bind
    (fun mem => peek mem (.slot 0 5)) = some 13 := by decide +kernel
example : (run sample (schedule [copyThird,.dead 3])).bind
    (fun mem => peek mem (.slot 3 5)) = none := by decide +kernel

example : word .wrapAdd (2^64 - 1) 1 = some 0 := by decide +kernel
example : word .wrapSub 0 1 = some (2^64 - 1) := by decide +kernel
example : word .wrapShl 1 65 = some 2 := by decide +kernel
example : word .wrapShr (2^63) 65 = some (2^62) := by decide +kernel
example : word .wrapShr 9 64 = some 9 := by decide +kernel
example : word .div 1 0 = none := by decide +kernel
example : word .rem 1 0 = none := by decide +kernel
example : calculate (releaseLayout.unsigned .u128) .wrapMul (2^127) 2 =
    some 0 := by decide +kernel
example : (cast (.scalar .u64 .u32) (.bits (2^32+1))).bind Datum.bits? =
    some 1 := by decide +kernel
example : unary sample (.bits 0) .isPower = some 0 := by decide +kernel
example : unary sample (.bits 17) .nextPower = some 32 := by decide +kernel
example : unary sample (.bits (2^63+1)) .nextPower = some 0 := by decide +kernel
private def stringSteps : List Step :=
  [.assign (.slot 6 7) (.use (.lit (.text "é!") 7) true),
   .assign (.slot 7 7) (.ref .shared (.deref (.slot 6 7) 8) (.copy (.metadata (.slot 6 7) 5))),
   .dead 6]

example : (run sample (schedule stringSteps)).bind
    (fun mem => peek mem (.metadata (.slot 7 7) 5)) = some 3 := by decide +kernel
example : (run sample (schedule stringSteps)).bind
    (fun mem => peek mem (.index (.deref (.slot 7 7) 8) (.fixed 1 5) 9)) =
    some 169 := by decide +kernel
example : (HayateRustUllbcStore.store sample (.staticText "abc") .vacant).isNone =
    true := by decide +kernel
private def through := Place.deref (.slot 4 3) 4

private def whole (k : Nat) := Address.element (.root (.allocation 1)) k

example : (write sample (element 1) (.bits 99)).bind
    (fun mem => (whole 1).load mem) = some (.bits 99) := by rfl
example : (write sample (element 2) (.bits 99)).isNone = true := by decide +kernel
example : (write sample through (.array [.bits 1,.bits 2])).bind
    (fun mem => (whole 2).load mem) = some (.bits 9) := by rfl
example : (write sample through (.array [.bits 1,.bits 2])).bind
    (fun mem => peek mem (.metadata (.slot 4 3) 5)) = some 2 := by decide +kernel
example : (write sample through (.array [.bits 1])).isNone = true := by decide +kernel
example : (write sample through (.array [.bits 1,.bits 2,.bits 3])).isNone =
    true := by decide +kernel
example : (write sample through (.vector [.bits 1,.bits 2])).isNone = true := by decide +kernel
example : (HayateRustUllbcStore.store sample (.slice (.staticText "ab") 2)
    (.array [.bits 1,.bits 2])).isNone = true := by decide +kernel
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcExamples
