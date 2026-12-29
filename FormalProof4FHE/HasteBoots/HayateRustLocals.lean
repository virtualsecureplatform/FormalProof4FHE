module
public import FormalProof4FHE.HasteBoots.HayateRustMir

@[expose] public section
/-!
# Observed immutable Rust locals

Each equation describes one local using direct references to other local
numbers. Ordinary results and successful Try continuations carry their
payloads. Every field follows declaration order. Dereferences and shared
slices use the same extensional representation as the typed input.

The equations are separate from the extractor's expanded expressions.
The kernel checks the result of resolving them at each call, at each
recorded return and at every observed switch.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustLocals
open HayateRustMir HayateRustCalls

noncomputable section

deriving instance DecidableEq for Expr

inductive Unary
  | shared | deref | payload | discriminant | widen | slice | range
  | ok | mapErr | inspect | branch | orElse | length | someValue | present
  | liftFlag | lifted | liftPayload | roundCount | logTwo | checkedLog | rounded
  | positive | u32 | result | zeroResult | firstOracle

inductive Binary
  | add | checkedAdd | mul | quotient | sub | shl | saturated | unequal | ge
  | idx | index | remaining | generator | width | pair | prepend | common

inductive Term
  | opaque
  | arg (i : Nat)
  | ret (letter : Nat)
  | reg (i : Nat)
  | field (i : Nat) (base : Term)
  | size (n : Nat)
  | flag (v : Bool)
  | bytes (v : List Nat)
  | named (s : String)
  | empty
  | absent
  | less (x : Term) (bound : Nat)
  | unary (op : Unary) (x : Term)
  | binary (op : Binary) (x y : Term)
  | select (branch yes no : Term)

def project : Nat → Expr → Expr
  | 0, .pair x _ | 0, .prepend x _ => x
  | 1, .pair _ y => y
  | i+1, .prepend _ tail => project i tail
  | i, other => .field i other

def Unary.apply (x : Expr) : Unary → Expr
  | .shared | .deref | .payload | .discriminant | .widen | .slice | .range
  | .ok | .mapErr | .inspect | .branch | .orElse => x
  | .length => .length x
  | .someValue => .someValue x
  | .present => .present x
  | .liftFlag => match x with | .present opt => opt | _ => .hole
  | .lifted => .field 7 x
  | .liftPayload => .field 2 (.field 0 x)
  | .roundCount => .length (.field 2 x)
  | .logTwo | .checkedLog => .logTwo x
  | .rounded => .rounded x
  | .positive => .unequal x (.size 0)
  | .u32 => .u32 x
  | .result => .result x
  | .zeroResult => .zeroResult x
  | .firstOracle => .firstOracle x

def Binary.apply (x y : Expr) : Binary → Expr
  | .add | .checkedAdd => .add x y
  | .mul => .mul x y
  | .quotient => .quotient x y
  | .sub => .sub x y
  | .shl => .shl x y
  | .saturated => .saturated x y
  | .unequal => .unequal x y
  | .ge => .ge x y
  | .idx => .idx x y
  | .index => match y with | .size i => .field i x | _ => .idx x y
  | .remaining => .remaining x y
  | .generator => .generator x y
  | .width => .width x y
  | .pair => .pair x y
  | .prepend => .prepend x y
  | .common => if x = y then x else .hole

abbrev File := Nat → Expr

def resolve (file : File) : Term → Expr
  | .opaque => .hole
  | .arg n => .arg n
  | .ret l => .ret l
  | .reg d => file d
  | .field i base => project i (resolve file base)
  | .size n => .size n
  | .flag v => .flag v
  | .bytes v => .bytes v
  | .named s => .named s
  | .empty => .empty
  | .absent => .absent
  | .less x n => .ge (.size (n-1)) (resolve file x)
  | .unary op x => op.apply (resolve file x)
  | .binary op x y => op.apply (resolve file x) (resolve file y)
  | .select b y n => .select (resolve file b) (resolve file y) (resolve file n)

/-- A finite slice of immutable definitions. The depth only limits
resolution of local aliases. It never limits execution of source loops. -/
structure Equations where
  depth : Nat
  definition : Nat → Term
  atCall : Nat → List Term
  atSwitch : Nat → Term

def build (defs : Nat → Term) : Nat → File
  | 0 => fun _ => .hole
  | n+1 => fun i => resolve (build defs n) (defs i)

def Equations.read (q : Equations) := resolve (build q.definition q.depth)

def Equations.operands (q : Equations) (ref : SiteRef) :=
  (q.atCall ref.point).map q.read

def Equations.probe (q : Equations) (guard : Guard) :=
  q.read (q.atSwitch guard.src)

def matchSite (q : Equations) (m : Method) (r : SiteRef) :=
  decide ((m.sites r.letter).operands[r.form]? = some (q.operands r))

def matchOption (q : Equations) (m : Method) : Option SiteRef → Bool
  | none => true
  | some r => matchSite q m r

def matchInstruction (q : Equations) (m : Method) : Instruction → Bool
  | .visit r => matchSite q m r
  | .invoke r _ _ worker => matchSite q m r && matchOption q m worker
  | _ => true

def matchArms (q : Equations) (m : Method) : Destinations → Bool
  | .choose arms => arms.all (fun a => matchOption q m a.marker)
  | _ => true

def matchesBlock (q : Equations) (m : Method) (b : Block) :=
  b.instructions.all (matchInstruction q m) &&
    matchArms q m (b.endOp.exits m.checked)

def checked (q : Equations) (m : Method) :=
  m.blocks.all (matchesBlock q m) && m.tests.all fun g => decide (q.probe g = g.expr)


end
end FormalProof4FHE.HasteBoots.HayateRustLocals
