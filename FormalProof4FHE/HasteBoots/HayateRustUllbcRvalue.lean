module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMove
public import FormalProof4FHE.HasteBoots.HayateRustSource.UllbcCoercions

@[expose] public section
/-!
# Compute the release rvalues and apply their effects to frame memory
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRvalue

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcEval (width unsigned)
open HayateRustSource (releaseLayout boxPointer equivalentDecls)
open HayateRustUllbcWords (op)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {mem after : Heap} {x y : Operand} {v : Datum} {f : BinOp}
def zeroInvalid : BinOp → Bool
  | .div | .rem => true
  | _ => false

/-- Apply 64-bit operators on bit vectors, including wrapping logical
    right shift. Division by zero has no normal result. -/
def word (f : BinOp) (x y : Nat) : Option Nat :=
  let a := BitVec.ofNat 64 x
  let b := BitVec.ofNat 64 y
  if zeroInvalid f && b.toNat == 0 then none
  else match f with
    | .wrapShr => some (a >>> (b.toNat % 64)).toNat
    | _ => (op f).map fun f' => (HayateRustWordEval.apply a b f').toNat

def calculate (ty : Nat) (f : BinOp) (x y : Nat) : Option Nat :=
  if ty = releaseLayout.unsigned .usize ∨ ty = releaseLayout.unsigned .u64 then word f x y
  else if ty = releaseLayout.unsigned .u32 then
    let a := unsigned .u32 x
    let b := unsigned .u32 y
    match f with
    | .eq => some (a == b).toNat
    | .ne => some (a != b).toNat
    | _ => none
  else if ty = releaseLayout.unsigned .u128 then
    match f with
    | .wrapMul => some (unsigned .u128 (x * y))
    | .ge => some (decide (unsigned .u128 x ≥ unsigned .u128 y)).toNat
    | _ => none
  else none

def binary (mem : Heap) (f : BinOp) (x y : Operand) : Option (Datum × Heap) := do
  let (a,next) ← take mem x
  let (b,after) ← take next y
  let z ← calculate x.ty f (← a.bits?) (← b.bits?)
  return (.bits z,after)

def cast : Cast → Datum → Option Datum
  | .scalar src dst, .bits n => some (.bits (unsigned dst (unsigned src n)))
  | .boolNot, .bits b => if b ≤ 1 then some (.bits (1-b)) else none
  | .boolToU64, .bits b => if b ≤ 1 then some (.bits b) else none
  | .unsize _ _ len, .pointer addr none => some (.pointer addr (some len))
  | .transmute src dst, .pointer addr none =>
    if boxPointer src dst then some (.pointer addr none) else none
  | _,_ => none

def aggregate : Aggregate → List Datum → Option Datum
  | .tuple, xs => some (.tuple xs)
  | .data id variant, xs => some (.data id variant xs)
  | .array _ n, xs => if xs.length = n then some (.array xs) else none
def borrow (mem : Heap) (src : Place) (metadata : Operand) : Option (Datum × Heap) := do
  let addr ← address mem src
  let (v,after) ← take mem metadata
  match v with
  | .tuple [] => some (.pointer addr none,after)
  | .bits n =>
    match addr with
    | .slice base old =>
      if n ≤ old then some (.pointer base (some n),after) else none
    | _ => some (.pointer addr (some n),after)
  | _ => none

def evaluate (mem : Heap) : Value → Option (Datum × Heap)
  | .use x _ => take mem x
  | .discriminant p => do return (.bits (← (← read mem p).tag),mem)
  | .ref _ src md | .rawShared src md => borrow mem src md
  | .binary f x y => binary mem f x y
  | .cast c x => do
    let (a,after) ← take mem x
    return (← cast c a,after)
  | .aggregate form args => do
    let (xs,after) ← takeAll mem args
    return (← aggregate form xs,after)
  | .repeatValue x _ n => do
    let (a,after) ← take mem x
    return (.array (List.replicate n a),after)

/-- Retain the variant and fields when Charon created two IDs for
    the same declaration. The reader compares all declaration fields
    except the ID and checks the type parameters. -/
def ascribe (ty : Nat) (rhs : Value) (v : Datum) : Option Datum :=
  match rhs with
  | .use arg _ =>
    match equivalentDecls arg.ty ty with
    | none => some v
    | some (src,dst) =>
      match v with
      | .data id variant xs => if id = src then some (.data dst variant xs) else none
      | _ => none
  | _ => some v

def assign (mem : Heap) (dst : Place) (rhs : Value) : Option Heap := do
  let (v,after) ← evaluate mem rhs
  HayateRustUllbcStore.write after dst (← ascribe dst.ty rhs v)

def step (mem : Heap) : Step → Option Heap
  | .live d | .dead d => some (HayateRustUllbcStore.replace mem (.localSlot d) .vacant)
  | .mention _ => some mem
  | .assign dst rhs => assign mem dst rhs
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRvalue
