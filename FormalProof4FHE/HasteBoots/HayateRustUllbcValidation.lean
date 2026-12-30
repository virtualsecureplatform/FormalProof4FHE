module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcProjection

@[expose] public section
/-!
# Local type IDs, writable destinations and monitoring sites on normal paths
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcValidation

open HayateRustUllbc HayateRustUllbcProjection
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024


/-- A bounded local type table for kernel reduction. The validity
    check below compares every entry against the original local list. -/
structure Slots where
  size : Nat
  bits : Nat

def encode : List Nat → Nat
  | [] => 0
  | t :: ts => t + (encode ts <<< 32)

def table (xs : List Nat) : Slots := ⟨xs.length, encode xs⟩

def atSlot (slots : Slots) (i : Nat) : Nat :=
  (slots.bits >>> (32 * i)) % 4294967296

def hasType (slots : Slots) (s t : Nat) :=
  decide (s < slots.size) && atSlot slots s == t

def faithful (xs : List Nat) :=
  (List.range xs.length).map (atSlot (table xs)) == xs

def indexOK (slots : Slots) : Index → Bool
  | .fixed .. => true
  | .copy s t => hasType slots s t

def placeOK (slots : Slots) : Place → Bool
  | .global .. => true
  | .slot s t => hasType slots s t
  | .deref p _ | .metadata p _ | .field p .. => placeOK slots p
  | .index p x _ => placeOK slots p && indexOK slots x

def argumentOK (slots : Slots) : Operand → Bool
  | .copy p | .move p => placeOK slots p
  | .lit .. => true

def valueOK (slots : Slots) : Value → Bool
  | .use x _ | .cast _ x | .repeatValue x .. => argumentOK slots x
  | .ref _ p a | .rawShared p a => placeOK slots p && argumentOK slots a
  | .discriminant p => placeOK slots p
  | .binary _ x y => argumentOK slots x && argumentOK slots y
  | .aggregate _ xs => xs.all (argumentOK slots)

def stepOK (slots : Slots) : Step → Bool
  | .live d | .dead d => decide (d < slots.size)
  | .mention p => placeOK slots p
  | .assign dst v => dst.base.isSome && placeOK slots dst && valueOK slots v

def targetOK (slots : Slots) : Target → Bool
  | .indirect x => argumentOK slots x
  | _ => true

def testOK (slots : Slots) (ty : Nat) (x : Operand) :=
  x.direct.isSome && x.ty == ty && argumentOK slots x

/-- A normal assertion reads the condition, never the panic payload. -/
def endOK (abi : Layout) (slots : Slots) : End → Bool
  | .check test _ _ _ _ | .bool test .. => testOK slots abi.boolean test
  | .switchInt test .. => testOK slots abi.isize test
  | .call inv .. => inv.dest.base.isSome && placeOK slots inv.dest &&
      targetOK slots inv.func && inv.args.all (argumentOK slots)
  | .drop p .. => placeOK slots p
  | _ => true
def resultSite (abi : Layout) (inv : Invocation) :=
  inv.dest.direct.isSome && abi.resultType inv.dest.ty

def comparison (abi : Layout) (cond : Operand) : Option Step → Bool
  | some (.assign (.slot d t) (.binary .ne x y)) =>
    cond.direct == some d && t == abi.boolean && x.ty == y.ty &&
      (x.ty == abi.unsigned .u32 || x.ty == abi.unsigned .usize)
  | _ => false

def trailer (abi : Layout) (cond : Operand) : Option Step → Bool
  | some (.assign (.slot d t) (.binary .gt x (.lit (.uint .usize 0) u))) =>
    cond.direct == some d && t == abi.boolean &&
      x.ty == abi.unsigned .usize && u == abi.unsigned .usize
  | _ => false

def hookOK (abi : Layout) (bb : BasicBlock) (hook : Hook) : Bool :=
  match hook, bb.exit with
  | .off, _ => true
  | .visit ref, .call inv .. => ref.point == 2 * bb.number && inv.dest.direct.isSome
  | .worker ref job, .call inv .. =>
      ref.point == 2 * bb.number && job.point == 2 * bb.number + 1 && resultSite abi inv
  | .call ref, .call inv .. => ref.point == 2 * bb.number &&
      inv.dest.direct.isSome && (abi.resultType inv.dest.ty || inv.dest.ty == abi.boolean)
  | .predicate ref, .call inv .. => ref.point == 2 * bb.number &&
      inv.dest.direct.isSome && inv.dest.ty == abi.boolean
  | .comparison ref, .bool cond .. =>
      ref.point == 2 * bb.number && comparison abi cond bb.body.getLast?
  | .trailer ref, .bool cond .. =>
      ref.point == 2 * bb.number && trailer abi cond bb.body.getLast?
  | .result ref, .ret => ref.point == 2 * bb.number
  | _, _ => false

def blockOK (abi : Layout) (slots : Slots) (hooks : Nat → Hook) (bb : BasicBlock) :=
  bb.body.all (stepOK slots) && endOK abi slots bb.exit && hookOK abi bb (hooks bb.number)

def valid (abi : Layout) (hooks : Nat → Hook) (fn : Body) : Bool :=
  decide (fn.arity < fn.locals.length) && faithful fn.locals &&
    fn.blocks.all (blockOK abi (table fn.locals) hooks)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcValidation
