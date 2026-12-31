module
public import FormalProof4FHE.HasteBoots.HayateSwitchSource

@[expose] public section
/-! A local frame for the release verifier. Shared borrows expose
immutable values. Mutable borrows name slots and projections so a call can
update a receiver or one of its fields. Moves retain the old value until the next storage marker.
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
  | wide (value : Nat)
  | ptr (slot : Nat)
  | subptr (slot : Nat) (path : List Nat)
  | fn (decl : Nat)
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

def part : Cell X → Nat → Cell X
  | .data _ get,i => get i
  | .vector n get,i => if i < n then get i else .empty
  | _,_ => .empty

def select (v : Cell X) (xs : List Nat) := xs.foldl part v

def replace (v : Cell X) (xs : List Nat) (w : Cell X) : Cell X :=
  match xs with
  | [] => w
  | i::is =>
    let update := fun (get : Nat → Cell X) j => if j = i then replace (get i) is w else get j
    match v with
    | .data tag get => .data tag (update get)
    | .vector n get => if i < n then .vector n (update get) else v
    | _ => v

def project : Cell X → Nat → Cell X
  | .ptr n,i => .subptr n [i]
  | .subptr n path,i => .subptr n (path ++ [i])
  | _,_ => .empty

def deref (bank : Bank X) : Cell X → Cell X
  | .ptr n => bank n
  | .subptr n path => (bank n).select path
  | x => x

def constant : Literal → Cell X
  | .uint .u128 n => .wide n
  | .uint _ n => .word n
  | .bool b => .flag b
  | .function id => .fn id
  | _ => .empty

def binary : BinOp → Cell X → Cell X → Cell X
  -- The slice equality loop takes a shared element address and
  -- immediately reads it. Keep the slice bound on the thin view.
  | .offset,.vector n get,.word i => if i < n then get i else .empty
  | .bitOr,.flag x,.flag y => .flag (x || y)
  | .eq,.wide x,.wide y => .flag (decide (x = y))
  | .div,.wide x,.wide y => if y = 0 then .empty else .wide (x / y)
  | .rem,.wide x,.wide y => if y = 0 then .empty else .wide (x % y)
  | .bitOr,.wide x,.wide y => .wide (x ||| y)
  | .wrapShr,.wide x,.word y => .wide (x >>> (y % 128))
  | .wrapShl,.wide x,.word y => .wide ((x <<< (y % 128)) % 2^128)
  | .wrapAdd,.wide x,.wide y => .wide ((x+y) % 2^128)
  | .wrapMul,.wide x,.wide y => .wide ((x*y) % 2^128)
  | .ne,.word x,.word y => .flag (decide (x ≠ y))
  | .eq,.word x,.word y => .flag (decide (x = y))
  | .lt,.word x,.word y => .flag (decide (x < y))
  | .le,.word x,.word y => .flag (decide (x ≤ y))
  | .gt,.word x,.word y => .flag (decide (x > y))
  | .ge,.word x,.word y => .flag (decide (x ≥ y))
  | .bitAnd,.word x,.word y => .word (x &&& y)
  | .bitOr,.word x,.word y => .word (x ||| y)
  | .bitXor,.word x,.word y => .word (x ^^^ y)
  | .div,.word x,.word y => if y = 0 then .empty else .word (x / y)
  | .rem,.word x,.word y => if y = 0 then .empty else .word (x % y)
  | .wrapShr,.word x,.word y => .word (x >>> (y % 64))
  | .wrapShl,.word x,.word y => .word ((x <<< (y % 64)) % 2^64)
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

def address (globals bank : Bank X) : Place → Cell X
  | .slot n _ => .ptr n
  | .deref x _ => view globals bank x
  | .field x _ i _ => (address globals bank x).project i
  | .index x (.fixed i _) _ => (address globals bank x).project i
  | .index x (.copy n _) _ =>
    match bank n with
    | .word i => (address globals bank x).project i
    | _ => .empty
  | _ => .empty

def store (bank : Bank X) (addr v : Cell X) : Bank X :=
  match addr with
  | .ptr n => put bank n v
  | .subptr n path => put bank n ((bank n).replace path v)
  | _ => bank

def operand (globals bank : Bank X) : Operand → Cell X
  | .copy x | .move x => view globals bank x
  | .lit v _ => .constant v

def expression (globals bank : Bank X) : Value → Cell X
  | .use op _ => operand globals bank op
  | .ref .shared x _ | .rawShared x _ => view globals bank x
  | .ref _ x _ => address globals bank x
  | .binary op x y => .binary op (operand globals bank x) (operand globals bank y)
  | .cast .boolNot x =>
    match operand globals bank x with
    | .flag b => .flag (!b)
    | _ => .empty
  | .cast (.rawPtr _ _) x =>
    match operand globals bank x with
    | .vector n get => .vector n get
    | .ptr k => .ptr k
    | .subptr k path => .subptr k path
    | _ => .empty
  -- Broadcast takes i64, retaining the bit pattern of the u64 round constant.
  | .cast .u64ToI64 x =>
    match operand globals bank x with
    | .word n => .word (n % 2^64)
    | _ => .empty
  | .cast .boolToU64 x =>
    match operand globals bank x with
    | .flag b => .word b.toNat
    | _ => .empty
  | .cast (.scalar .u64 .u128) x =>
    match operand globals bank x with
    | .word n => .wide n
    | _ => .empty
  | .cast (.scalar .u128 .u64) x =>
    match operand globals bank x with
    | .wide n => .word (n % 2^64)
    | _ => .empty
  | .cast (.scalar .u128 .u128) x => operand globals bank x
  | .cast (.scalar .u32 .usize) x | .cast (.scalar .u32 .u64) x => operand globals bank x
  | .cast (.scalar .usize .u64) x | .cast (.scalar .u64 .usize) x => operand globals bank x
  | .cast (.scalar .usize .u8) x =>
    match operand globals bank x with
    | .word n => .word (n % 256)
    | _ => .empty
  | .cast (.scalar .usize .u32) x =>
    match operand globals bank x with
    | .word n => .word (n % 2^32)
    | _ => .empty
  -- Lifetime-only casts of the two monomorphized draw closures.
  | .cast (.transmute 4618 20003) x | .cast (.transmute 13181 20102) x =>
    operand globals bank x
  -- NonNull to raw pointer for the boxed singleton in the two release crates.
  | .cast (.transmute 4882 4762) x | .cast (.transmute 5254 5115) x =>
    operand globals bank x
  | .cast (.unsize _ _ _) x => operand globals bank x
  | .repeatValue x _ n => .vector n (fun _ => operand globals bank x)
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
  | .assign dst value => store bank (address globals bank dst) (expression globals bank value)
  | _ => bank

def update (globals bank : Bank X) (xs : List Step) := xs.foldl (change globals) bank

end Bank

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
