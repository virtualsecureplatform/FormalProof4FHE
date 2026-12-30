module
public import FormalProof4FHE.HasteBoots.HayateSwitchSource

@[expose] public section
/-! A local frame for the release verifier. Shared borrows expose
immutable values. Mutable borrows name slots so that a call can update
its receiver. Moves retain the old value until the next storage marker.
The semantics concerns normal paths of borrow-checked code. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}


inductive Cell (X : Type) where
  | empty
  | flag (value : Bool)
  | word (value : Nat)
  | ptr (slot : Nat)
  | data (variant : Nat) (fields : Nat → Cell X)
  | vector (size : Nat) (get : Nat → Cell X)
  | iter (size : Nat) (get : Nat → Cell X) (pos : Nat)
  | custom (value : X)

abbrev Bank (X : Type) := Nat → Cell X

namespace Cell

def pair (x y : Cell X) : Cell X := .data 0 fun j =>
  if j = 0 then x else if j = 1 then y else .empty

def present (x : Cell X) : Cell X := .data 1 (fun j => if j = 0 then x else .empty)
def absent : Cell X := .data 0 (fun _ => .empty)

def field (v : Cell X) (j : Nat) : Cell X :=
  match v with
  | .data _ get => get j
  | _ => .empty

def deref (bank : Bank X) : Cell X → Cell X
  | .ptr n => bank n
  | x => x

def constant : Literal → Cell X
  | .uint _ n => .word n
  | .bool b => .flag b
  | _ => .empty

def binary : BinOp → Cell X → Cell X → Cell X
  | .ne,.word x,.word y => .flag (decide (x ≠ y))
  | .eq,.word x,.word y => .flag (decide (x = y))
  | .lt,.word x,.word y => .flag (decide (x < y))
  | .le,.word x,.word y => .flag (decide (x ≤ y))
  | .wrapAdd,.word x,.word y => .word ((x+y) % 2^64)
  | .wrapSub,.word x,.word y => .word ((x+2^64-y) % 2^64)
  | .wrapMul,.word x,.word y => .word ((x*y) % 2^64)
  | _,_,_ => .empty

end Cell

namespace Bank

def put (bank : Bank X) (n : Nat) (v : Cell X) : Bank X :=
  fun i => if i = n then v else bank i

def view (globals bank : Bank X) : Place → Cell X
  | .slot n _ => bank n
  | .global n _ => globals n
  | .field x _ i _ => (view globals bank x).field i
  | .deref x _ => (view globals bank x).deref bank
  | .metadata x _ =>
    match view globals bank x with
    | .vector n _ => .word n
    | _ => .empty
  | .index x j _ =>
    let index := match j with
      | .copy n _ => bank n
      | .fixed n _ => Cell.word n
    match view globals bank x, index with
    | .vector n get,.word i => if i < n then get i else .empty
    | _,_ => .empty

def operand (globals bank : Bank X) : Operand → Cell X
  | .copy x | .move x => view globals bank x
  | .lit v _ => .constant v

def expression (globals bank : Bank X) : Value → Cell X
  | .use op _ => operand globals bank op
  | .ref .shared x _ => view globals bank x
  | .ref _ (.slot i _) _ => .ptr i
  | .ref _ (.deref x _) _ => view globals bank x
  | .binary op x y => .binary op (operand globals bank x) (operand globals bank y)
  | .cast (.scalar .u32 .usize) x => operand globals bank x
  | .cast (.unsize _ _ _) x => operand globals bank x
  | .discriminant x =>
    match view globals bank x with
    | .data tag _ => .word tag
    | _ => .empty
  | .aggregate (.data _ tag) xs =>
    .data (tag.getD 0) (fun j => (xs[j]?.map (operand globals bank)).getD .empty)
  | .aggregate .tuple xs => .data 0 (fun j => (xs[j]?.map (operand globals bank)).getD .empty)
  | .aggregate (.array _ n) xs =>
    .vector n (fun j => (xs[j]?.map (operand globals bank)).getD .empty)
  | _ => .empty

def change (globals bank : Bank X) : Step → Bank X
  | .live n | .dead n => put bank n .empty
  | .assign (.slot n _) value => put bank n (expression globals bank value)
  | _ => bank

def update (globals bank : Bank X) (xs : List Step) := xs.foldl (change globals) bank

end Bank

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
