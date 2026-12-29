module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcInput

@[expose] public section
/-!
# Read typed ULLBC places through aggregate fields, addresses and slice metadata
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcHeap

open HayateRustUllbc
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024


/-- Pointers target locations in the current frame or an allocation
    supplied by its caller. Addresses never contain a Lean function. -/
inductive Root
  | localSlot (d : Nat)
  | global (decl : Nat)
  | allocation (id : Nat)
  deriving DecidableEq

inductive Address
  | root (base : Root)
  | staticText (s : String)
  | field (base : Address) (form : Field) (index : Nat)
  | element (base : Address) (index : Nat)
  | metadata (base : Address)
  | slice (base : Address) (length : Nat)

/-- A field can be uninitialized after a move. Integers, Booleans
    and nonnegative discriminants use their unsigned bit patterns. -/
inductive Datum
  | vacant
  | bits (n : Nat)
  | function (decl : Nat)
  | tuple (fields : List Datum)
  | data (decl : Nat) (variant : Option Nat) (fields : List Datum)
  | array (values : List Datum)
  | vector (values : List Datum)
  | pointer (target : Address) (length : Option Nat)

abbrev Heap := Root → Datum

def Datum.present : Datum → Option Datum
  | .vacant => none
  | x => some x

def Datum.bits? : Datum → Option Nat
  | .bits n => some n
  | _ => none

def Datum.tag : Datum → Option Nat
  | .data _ (some n) _ => some n
  | _ => none

def Datum.target : Datum → Option Address
  | .pointer addr none => some addr
  | .pointer addr (some n) => some (.slice addr n)
  | _ => none

def Datum.metadata : Datum → Option Nat
  | .pointer _ (some n) => some n
  | _ => none

def Datum.fields : Datum → Field → Option (List Datum)
  | .tuple xs,.tuple n => if xs.length = n then some xs else none
  | .data id variant xs,.adt decl form =>
    if id = decl ∧ variant = form then some xs else none
  | _,_ => none

def Datum.elements : Datum → Option (List Datum)
  | .array xs | .vector xs => some xs
  | _ => none
/-- A Rust string literal is an immutable reference to its UTF-8
    bytes. Its address survives a move or the end of a local slot. -/
def textBytes (s : String) := s.toUTF8.data.toList.map fun b => Datum.bits b.toNat

def Address.load (mem : Heap) : Address → Option Datum
  | .root base => (mem base).present
  | .staticText s => some (.array (textBytes s))
  | .field base form k => do
    let obj ← base.load mem
    let fields ← obj.fields form
    (← fields[k]?).present
  | .element base k => do
    let obj ← base.load mem
    let xs ← obj.elements
    (← xs[k]?).present
  | .metadata base => do
    let obj ← base.load mem
    return .bits (← obj.metadata)
  | .slice base n => do
    let obj ← base.load mem
    let xs ← obj.elements
    if n ≤ xs.length then some (.array (xs.take n)) else none

def position (mem : Heap) : Index → Option Nat
  | .copy s _ => (mem (.localSlot s)).bits?
  | .fixed n _ => some n

def address (mem : Heap) : Place → Option Address
  | .slot d _ => some (.root (.localSlot d))
  | .global decl _ => some (.root (.global decl))
  | .deref p _ => do
    let addr ← address mem p
    let ptr ← addr.load mem
    ptr.target
  | .field p form k _ => do return .field (← address mem p) form k
  | .metadata p _ => do return .metadata (← address mem p)
  | .index p off _ => do return .element (← address mem p) (← position mem off)

def read (mem : Heap) (p : Place) : Option Datum := do
  let addr ← address mem p
  addr.load mem

def literal : Literal → Datum
  | .uint _ n => .bits n
  | .bool b => .bits b.toNat
  | .unit => .tuple []
  | .text s => .pointer (.staticText s) (some s.utf8ByteSize)
  | .function f => .function f

def operand (mem : Heap) : Operand → Option Datum
  | .copy p | .move p => read mem p
  | .lit x _ => some (literal x)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcHeap
