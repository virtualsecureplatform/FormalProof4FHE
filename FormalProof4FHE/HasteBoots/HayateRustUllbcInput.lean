module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOperations

@[expose] public section
/-!
# Classify live scalar inputs by their actual source operands
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcInput

open HayateRustSource HayateRustUllbc
open HayateRustUllbcWords (steps)
open HayateRustUllbcProjection (Hook)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024


/-- Only the additional arithmetic used at live local positions.
    The independent expressions already have their own evaluator. -/
inductive Arithmetic
  | mul | sub | lt | ne | ne32 | ge128

inductive Unary
  | length | sliceLength | isEmpty | isNone | isPower | nextPower

inductive Input
  | read (p : Place)
  | discriminant (p : Place)
  | tag (v : Nat)
  | cast32 (x : Operand)
  | cast64 (x : Operand)
  | binary (op : Arithmetic) (x y : Operand)
  | unary (op : Unary) (x : Operand)
  | saturatingSub (x y : Operand)
  | external (inv : Invocation)

def usize := releaseLayout.unsigned .usize

def arith (t : Nat) (op : BinOp) (x y : Operand) : Option Input :=
  if x.ty != y.ty then none else
  match op with
  | .wrapMul => if t = usize ∧ x.ty = usize then some (.binary .mul x y) else none
  | .wrapSub => if t = usize ∧ x.ty = usize then some (.binary .sub x y) else none
  | .lt => if t = releaseLayout.boolean ∧ x.ty = usize then some (.binary .lt x y) else none
  | .ne =>
    if t ≠ releaseLayout.boolean then none
    else if x.ty = usize then some (.binary .ne x y)
    else if x.ty = releaseLayout.unsigned .u32 then some (.binary .ne32 x y)
    else none
  | .ge => if t = releaseLayout.boolean ∧ x.ty = releaseLayout.unsigned .u128 then
      some (.binary .ge128 x y) else none
  | _ => none

def value (t : Nat) : Value → Option Input
  | .use (.copy p) _ | .use (.move p) _ =>
    if t = p.ty ∧ (t = usize ∨ t = releaseLayout.boolean) then some (.read p) else none
  | .discriminant p => if t = releaseLayout.isize then some (.discriminant p) else none
  | .aggregate (.data _ (some v)) _ => some (.tag v)
  | .cast (.scalar .u32 .usize) x =>
    if t = usize ∧ x.ty = releaseLayout.unsigned .u32 then some (.cast32 x) else none
  | .cast (.scalar .u64 .usize) x =>
    if t = usize ∧ x.ty = releaseLayout.unsigned .u64 then some (.cast64 x) else none
  | .binary f a b => arith t f a b
  | _ => none
def unary (op : Unary) (inv : Invocation) (dst : Nat) (word : Bool := false) : Option Input :=
  match inv.args with
  | [x] =>
    if inv.dest.ty == dst && (!word || x.ty == usize) then some (.unary op x) else none
  | _ => none

def call (inv : Invocation) : Option Input :=
  let path := inv.func.path
  if path == "alloc::vec::impl::len" then unary .length inv usize
  else if path == "core::slice::impl::len" then unary .sliceLength inv usize
  else if path == "alloc::vec::impl::is_empty" then unary .isEmpty inv releaseLayout.boolean
  else if path == "core::option::impl::is_none" then unary .isNone inv releaseLayout.boolean
  else if path == "core::num::impl::is_power_of_two" then unary .isPower inv releaseLayout.boolean true
  else if path == "core::num::impl::next_power_of_two" then unary .nextPower inv usize true
  else if path == "core::num::impl::saturating_sub" then
    match inv.args with
    | [x,y] =>
      if inv.dest.ty = usize ∧ x.ty = usize ∧ y.ty = usize then some (.saturatingSub x y)
      else none
    | _ => none
  else some (.external inv)

/-- A visit records its result first. The local destination write
    follows one position later. An unmonitored call writes immediately. -/
def ending (hook : Hook) (offset : Nat) : End → Option Input
  | .call inv _ _ =>
    if inv.dest.direct.isSome then
      match hook,offset with
      | .off,0 | .visit _,1 => call inv
      | _,_ => none
    else none
  | _ => none

def plan (i : Nat) (raw : BasicBlock) (k : Nat) : Option Input :=
  match (steps raw)[k]? with
  | some (.assign (.slot _ t) v) => value t v
  | some _ => none
  | none => ending (siteHooks i raw.number) (k - (steps raw).length) raw.exit
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcInput
