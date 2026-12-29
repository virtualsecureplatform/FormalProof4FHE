module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStore

@[expose] public section
/-!
# Evaluate live assignments and integer, vector, slice and option operations
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcEval

open HayateRustUllbc HayateRustUllbcInput HayateRustUllbcHeap
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {mem : Heap} {x y : Operand} {n : Nat}
def width : Size → Nat
  | .u8 => 8
  | .u32 => 32
  | .u64 | .usize => 64
  | .u128 => 128

def unsigned (sz : Size) (n : Nat) := n % 2^(width sz)

def bits (mem : Heap) (x : Operand) := (operand mem x).bind Datum.bits?

def tagOrBits : Datum → Option Nat
  | .bits n | .data _ (some n) _ => some n
  | _ => none

def arithmetic (x y : Nat) : Arithmetic → Nat
  | .mul => unsigned .usize (x * y)
  | .sub => unsigned .usize (unsigned .usize x + 2^64 - unsigned .usize y)
  | .lt => (decide (unsigned .usize x < unsigned .usize y)).toNat
  | .ne => (unsigned .usize x != unsigned .usize y).toNat
  | .ne32 => (unsigned .u32 x != unsigned .u32 y).toNat
  | .ge128 => (decide (unsigned .u128 y ≤ unsigned .u128 x)).toNat

def vectorLen (mem : Heap) (ptr : Datum) : Option Nat := do
  let addr ← ptr.target
  match ← addr.load mem with
  | .vector xs => some xs.length
  | _ => none

def discriminant (mem : Heap) (ptr : Datum) : Option Nat := do
  let addr ← ptr.target
  (← addr.load mem).tag

def power (n : Nat) := n != 0 && (n &&& (n - 1)) == 0

def nextPower (n : Nat) :=
  if n ≤ 1 then 1 else unsigned .usize (2^(Nat.log2 (n - 1) + 1))

def unary (mem : Heap) (x : Datum) : Unary → Option Nat
  | .length => vectorLen mem x
  | .sliceLength => x.metadata
  | .isEmpty => (vectorLen mem x).map fun n => (n == 0).toNat
  | .isNone => (discriminant mem x).map fun n => (n == 0).toNat
  | .isPower => x.bits?.map fun n => (power (unsigned .usize n)).toNat
  | .nextPower => x.bits?.map fun n => nextPower (unsigned .usize n)
/-- A library implementation returns a value for the actual
    invocation and argument values. Its tag or bits can be observed. -/
abbrev Library := Invocation → List Datum → Option Datum

def eval (mem : Heap) (lib : Library) : Input → Option Nat
  | .read p => (read mem p).bind Datum.bits?
  | .discriminant p => (read mem p).bind Datum.tag
  | .tag v => some v
  | .cast32 x => (bits mem x).map (unsigned .u32)
  | .cast64 x => (bits mem x).map (unsigned .u64)
  | .binary op x y => do return arithmetic (← bits mem x) (← bits mem y) op
  | .unary op x => do unary mem (← operand mem x) op
  | .saturatingSub x y => do return unsigned .usize (← bits mem x) - unsigned .usize (← bits mem y)
  | .external inv => do
    let args ← inv.args.mapM (operand mem)
    let out ← lib inv args
    tagOrBits out

def imported : Input → Bool
  | .external _ => true
  | _ => false

theorem independent (mem : Heap) (f g : Library) {site : Input}
    (localSite : imported site = false) :
    eval mem f site = eval mem g site := by
  cases site <;> first | rfl | contradiction

theorem result {inv : Invocation} {lib : Library}
    (h : eval mem lib (.external inv) = some n) :
    ∃ args out, inv.args.mapM (operand mem) = some args ∧
      lib inv args = some out ∧ tagOrBits out = some n := by
  rw [eval] at h
  obtain ⟨args,read,run⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨out,call,bits⟩ := Option.bind_eq_some_iff.mp run
  exact ⟨args,out,read,call,bits⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcEval
