module
public import FormalProof4FHE.HasteBoots.HayateRustMir

@[expose] public section
/-!
# Normal Rust ULLBC statements and terminators for the release verifier
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbc

/- Type, declaration and global numbers below index the same pinned
    Charon extraction. Source spans and region arguments are omitted.
    Index offsets are either a copied local or a constant usize. -/
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

inductive Size
  | u8 | u32 | u64 | u128 | usize

inductive Literal
  | uint (size : Size) (value : Nat)
  | bool (value : Bool)
  | text (value : String)
  | unit
  | function (decl : Nat)

inductive Field
  | adt (decl : Nat) (variant : Option Nat)
  | tuple (arity : Nat)

inductive Index
  | copy (slot ty : Nat)
  | fixed (value ty : Nat)

inductive Place
  | slot (number ty : Nat)
  | global (decl ty : Nat)
  | deref (base : Place) (ty : Nat)
  | field (base : Place) (layout : Field) (index ty : Nat)
  | metadata (base : Place) (ty : Nat)
  | index (base : Place) (offset : Index) (ty : Nat)
inductive Operand
  | copy (src : Place)
  | move (src : Place)
  | lit (value : Literal) (ty : Nat)

/-- Integer addition, subtraction, multiplication and shift use the
    wrapping release mode. Div and rem require a nonzero divisor. -/
inductive BinOp
  | wrapAdd | wrapSub | wrapMul | wrapShl | div | rem
  | bitOr | bitAnd | eq | ne | lt | le | gt | ge
  | wrapShr
  | offset
  | bitXor

/-- Unary operations in the extracted fragments. Charon represents
    both casts and Boolean negation with UnaryOp. -/
inductive Cast
  | scalar (src dst : Size)
  | unsize (src dst len : Nat)
  | transmute (src dst : Nat)
  | boolToU64
  | boolNot
  | rawPtr (src dst : Nat)
  | u64ToI64

inductive Borrow
  | shared | exclusive | twoPhase | uniqueImmutable

inductive Aggregate
  | data (decl : Nat) (variant : Option Nat)
  | tuple
  | array (ty len : Nat)

inductive Value
  | use (arg : Operand) (flag : Bool)
  | ref (kind : Borrow) (src : Place) (metadata : Operand)
  | rawShared (src : Place) (metadata : Operand)
  | binary (op : BinOp) (left right : Operand)
  | cast (op : Cast) (arg : Operand)
  | discriminant (src : Place)
  | aggregate (form : Aggregate) (fields : List Operand)
  | repeatValue (value : Operand) (ty len : Nat)

inductive Step
  | live (slot : Nat)
  | dead (slot : Nat)
  | mention (src : Place)
  | assign (dst : Place) (rhs : Value)
inductive Target
  | direct (id : Nat) (name : String)
  | trait (decl method : Nat) (name : String)
  | indirect (arg : Operand)

structure Invocation where
  dest : Place
  func : Target
  args : List Operand

/-- Diagnostic payloads. They are retained verbatim but not read on
    a normal path. In particular, some diagnostic local numbers in
    the pinned extraction differ from the comparison operands. -/
inductive Panic
  | bounds (len index : Operand)
  | division (rhs : Operand)
  | remainder (rhs : Operand)

/-- Only a normal return is a success. Keep the unwind edges distinct
    from the normal edges and retain the exact assertion operands. -/
inductive End
  | ret
  | abort (panic : Bool)
  | jump (dest : Nat)
  | drop (src : Place) (destructor dest unwind : Nat)
  | check (test : Operand) (expected : Bool) (failure : Panic) (dest unwind : Nat)
  | call (inv : Invocation) (dest unwind : Nat)
  | bool (test : Operand) (yes no : Nat)
  | switchInt (test : Operand) (arms : List (Nat × Nat)) (fallback : Nat)

structure BasicBlock where
  number : Nat
  body : List Step
  exit : End

structure Body where
  decl : Nat
  arity : Nat
  locals : List Nat
  blocks : List BasicBlock
def Place.ty : Place → Nat
  | .slot _ t | .global _ t | .deref _ t | .field _ _ _ t | .metadata _ t | .index _ _ t => t

def Place.direct : Place → Option Nat
  | .slot i _ => some i
  | _ => none

def Place.base : Place → Option Nat
  | .slot i _ => some i
  | .global .. => none
  | .deref x _ | .field x .. | .metadata x _ | .index x .. => Place.base x

def Operand.ty : Operand → Nat
  | .copy p | .move p => p.ty
  | .lit _ t => t

def Operand.direct : Operand → Option Nat
  | .copy p | .move p => p.direct
  | .lit .. => none

def Target.path : Target → String
  | .direct _ name | .trait _ _ name => name
  | .indirect _ => "<indirect>"
end
end FormalProof4FHE.HasteBoots.HayateRustUllbc
