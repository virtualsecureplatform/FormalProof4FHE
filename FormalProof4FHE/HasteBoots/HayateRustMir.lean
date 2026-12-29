module
public import FormalProof4FHE.HasteBoots.HayateRustRun

@[expose] public section
/-!
# Normal execution of the verifier basic blocks

The syntax keeps Rust block and local numbers. The registers store natural
number discriminants and integer switch values. Opaque computations can
write arbitrary values. A panic, an abort or an unwind has no accepting
normal continuation. The translation from blocks to the smaller boolean
control graph is checked separately in Lean for each monomorphization.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustMir
open HayateRustCalls HayateRustFlow

noncomputable section

/-- Index in the method's call table, and the actual argument variant
for this basic block when several blocks have the same callee. The
point is twice the Rust block number, plus one for a callback. -/
structure SiteRef where
  letter : Nat
  form : Nat
  point : Nat

inductive Statement
  | live (d : Nat)
  | other (d : Nat)
  | use (d src : Nat)
  | discriminant (d src : Nat)
  | result (d variant : Nat)
  | ne (d : Nat) (ref : SiteRef)

inductive Callee
  | other
  | unwrap (src : Nat)
  | residual
  | branch (src : Nat)
  | map (src : Nat)
  | visit (ref : SiteRef)
  | result (ref : SiteRef)
  | expectFalse (ref : SiteRef)
  | expectTrue (ref : SiteRef)
  | parallel (ref worker : SiteRef)

inductive Terminator
  | abort
  | ret (post : Option SiteRef)
  | jump (target : Nat)
  | drop (target : Nat)
  | assertOk (target : Nat)
  | invoke (d : Nat) (fn : Callee) (target : Nat)
  | bool (slot yes no : Nat) (onFalse : Option SiteRef)
  | switchInt (slot : Nat) (cases : List (Nat × Nat)) (fallback : Nat)

/-- Optional immutable discriminant checks have a key local to the
function. No target or test is read from the certified graph. -/
structure Block where
  number : Nat
  serial : Nat
  probe : Nat
  statements : List Statement
  endOp : Terminator

structure Method where
  checked : Bool
  mask : Nat
  blocks : List Block
  tests : List Guard
  sites : Nat → Site

abbrev Register := Nat → Nat

def set (s : Register) (d n : Nat) : Register :=
  fun i => if i = d then n else s i

inductive Rhs
  | any
  | tag (n : Nat)
  | read (i : Nat)

def Rhs.allows (s : Register) (n : Nat) : Rhs → Prop
  | .any => True
  | .tag v => n = v
  | .read i => n = s i

inductive Poll
  | result
  | expectFalse
  | expectTrue

def Poll.accept : Poll → Nat → Bool
  | .result | .expectFalse => fun n => n == 0
  | .expectTrue => fun n => !(n == 0)

inductive Instruction
  | put (d : Nat) (v : Rhs)
  | unwrap (i : Nat)
  | visit (ref : SiteRef)
  | invoke (ref : SiteRef) (d : Nat) (how : Poll) (worker : Option SiteRef)

def Statement.interpret : Statement → Instruction
  | .live d | .other d => .put d .any
  | .use d i | .discriminant d i => .put d (.read i)
  | .result d n => .put d (.tag n)
  | .ne d ref => .invoke ref d .expectFalse none

def Callee.interpret (d : Nat) : Callee → List Instruction
  | .other => [.put d .any]
  | .unwrap src => [.unwrap src,.put d .any]
  | .residual => [.put d (.tag 1)]
  | .branch src | .map src => [.put d (.read src)]
  | .visit ref => [.visit ref,.put d .any]
  | .result ref => [.invoke ref d .result none]
  | .expectFalse ref => [.invoke ref d .expectFalse none]
  | .expectTrue ref => [.invoke ref d .expectTrue none]
  | .parallel ref worker => [.invoke ref d .result (some worker)]

def Block.instructions (b : Block) : List Instruction :=
  b.statements.map Statement.interpret ++ match b.endOp with
    | .invoke d fn _ => fn.interpret d
    | .ret (some ref) => [.visit ref]
    | _ => []

/-- Ordinary exits refer to the next Rust block by its number plus one.
Zero is reserved for a normal return to the caller. -/
structure Arm where
  slot : Nat
  positive : Bool
  tags : List Nat
  dst : Nat
  marker : Option SiteRef

def Arm.allows (a : Arm) (r : Register) : Prop :=
  a.tags.contains (r a.slot) = a.positive

inductive Destinations
  | stop
  | goto (pc : Nat)
  | choose (arms : List Arm)

def Terminator.exits (checked : Bool) : Terminator → Destinations
  | .abort => .stop
  | .ret _ =>
    if checked then .choose [⟨0,true,[0],0,none⟩] else .goto 0
  | .jump t | .assertOk t | .drop t | .invoke _ _ t => .goto (t+1)
  | .bool i y n hook =>
    .choose [⟨i,false,[0],y+1,none⟩,⟨i,true,[0],n+1,hook⟩]
  | .switchInt i cases other =>
    .choose (cases.map (fun p => ⟨i,true,[p.1],p.2+1,none⟩) ++
      [⟨i,false,cases.map Prod.fst,other+1,none⟩])

/-- The ordered record between entry and normal return. Tests leave
the transcript unchanged. A failed checked call still has an event. -/
inductive Tick (D : Type)
  | test (g : Guard)
  | call (ref : SiteRef) (ok : Bool) (data : D)

variable {D : Type}

def Tick.events : Tick D → List (Event D)
  | .test _ => []
  | .call ref ok data => [⟨ref.letter,ok,data⟩]

def events (xs : List (Tick D)) : List (Event D) := xs.flatMap Tick.events

def visits (ref : SiteRef) (xs : List D) :=
  xs.map fun x => Tick.call ref true x

inductive Workers : Option SiteRef → List (Tick D) → Prop
  | none : Workers none []
  | callbacks (ref : SiteRef) (xs : List D) : Workers (some ref) (visits ref xs)

/-- The outcome is the actual destination tag. In the parallel case a
linearization of complete read-only callbacks precedes the returned tag. -/
inductive Step : Instruction → Register → List (Tick D) → Register → Prop
  | put (r : Register) (d n : Nat) (v : Rhs) (value : v.allows r n) :
      Step (.put d v) r [] (set r d n)
  | unwrap (r : Register) (i : Nat) (ok : r i = 0) :
      Step (.unwrap i) r [] r
  | visit (r : Register) (ref : SiteRef) (x : D) :
      Step (.visit ref) r [.call ref true x] r
  | invoke {worker ts} (r : Register) (ref : SiteRef) (d n : Nat) (how : Poll) (x : D)
      (calls : Workers worker ts) :
      Step (.invoke ref d how worker) r (ts ++ [.call ref (how.accept n) x]) (set r d n)

inductive Steps : List Instruction → Register → List (Tick D) → Register → Prop
  | nil (r) : Steps [] r [] r
  | cons {op ops r s t xs ys} (first : Step op r xs s) (tail : Steps ops s ys t) :
      Steps (op :: ops) r (xs ++ ys) t

def markers (x : D) : Option SiteRef → List (Tick D)
  | none => []
  | some ref => [.call ref true x]

def checks (m : Method) (b : Block) (dst : Nat) : List Guard :=
  m.tests.filter (fun g => g.src == b.probe && g.dst == dst)

inductive Exit (m : Method) (b : Block) (r : Register) :
    Destinations → List (Tick D) → Nat → Prop
  | goto (pc : Nat) : Exit m b r (.goto pc) [] pc
  | branch {arms a} (x : D) (taken : a ∈ arms) (test : Arm.allows a r) :
      Exit m b r (.choose arms)
        ((checks m b a.dst).map Tick.test ++ markers x a.marker) a.dst

/-- No bound on the number of blocks, loop iterations, or registers.
Only finite normal returns have derivations. -/
inductive Walk (m : Method) : Nat → Register → List (Tick D) → Prop
  | done (r) : Walk m 0 r []
  | enter {b r s dst xs ys zs} (block : b ∈ m.blocks)
      (body : Steps b.instructions r xs s)
      (term : Exit m b s (b.endOp.exits m.checked) ys dst)
      (next : Walk m dst s zs) :
      Walk m (b.number+1) r (xs ++ ys ++ zs)

/-! ## Boolean projection of the source blocks -/

structure Output where
  act : Action
  worker : Option Nat

def single (a : Action) : Output := ⟨a,none⟩

def Rhs.action (mask d : Nat) : Rhs → Action
  | .any => .unknown d
  | .tag v => .set d (v == 0)
  | .read i => if mask.testBit i then .copy d i else .unknown d

def Poll.action (l d : Nat) : Poll → Action
  | .result | .expectFalse => .call l d
  | .expectTrue => .predicate l d

def Instruction.project (mask : Nat) : Instruction → Option Output
  | .put d v => if mask.testBit d then some (single (v.action mask d)) else none
  | .unwrap i => if mask.testBit i then some (single (.guard i true)) else none
  | .visit ref => some (single (.visit ref.letter))
  | .invoke ref d how worker => some ⟨how.action ref.letter d,worker.map SiteRef.letter⟩

def Arm.project (mask : Nat) (a : Arm) : Action :=
  match a.marker with
  | some ref => .visit ref.letter
  | none =>
    if !mask.testBit a.slot then .skip
    else if a.positive then
      if a.tags == [0] then .guard a.slot true
      else if a.tags.contains 0 then .skip else .guard a.slot false
    else if a.tags.contains 0 then .guard a.slot false else .skip

/-- Projected program points created inside a block start at its serial
number. No disjointness oracle or arithmetic on Rust successor IDs is
needed to prove inclusion in the certified graph. -/
def head (pc dst : Nat) (ops : List Output) : Nat := if ops.isEmpty then dst else pc

def main (pc serial dst : Nat) : List Output → Graph
  | [] => []
  | op :: ops => ⟨pc,op.act,head serial dst ops⟩ :: main serial (serial+1) dst ops

def repeatAt (pc : Nat) : Option Nat → Graph
  | none => []
  | some l => [⟨pc,.visit l,pc⟩]

def callbacks (pc serial : Nat) : List Output → Graph
  | [] => []
  | op :: ops => repeatAt pc op.worker ++ callbacks serial (serial+1) ops

def Block.outputs (m : Method) (b : Block) :=
  b.instructions.filterMap (Instruction.project m.mask)

def Block.sink (m : Method) (b : Block) :=
  let n := (b.outputs m).length
  if n = 0 then b.number+1 else b.serial + n - 1

def Block.spine (m : Method) (b : Block) : Graph :=
  let ops := b.outputs m
  let pc := b.number + 1
  match b.endOp.exits m.checked with
  | .stop => []
  | .goto dst => if ops.isEmpty then [⟨pc,.skip,dst⟩] else main pc b.serial dst ops
  | .choose _ => main pc b.serial (b.sink m) ops

def Block.fan (m : Method) (b : Block) : Graph :=
  match b.endOp.exits m.checked with
  | .choose arms => arms.map (fun a => ⟨b.sink m,a.project m.mask,a.dst⟩)
  | _ => []

def Block.repeats (m : Method) (b : Block) : Graph :=
  callbacks (b.number+1) b.serial (b.outputs m)

def Method.graph (m : Method) : Graph :=
  m.blocks.flatMap (fun b => b.spine m ++ b.fan m) ++ m.blocks.flatMap (Block.repeats m)

/-- A guard can only restrict its associated source switch. In
particular no immutable test can block an earlier assignment or a
worker callback. All three checks are decidable on the generated code. -/
def Block.clean (m : Method) (b : Block) :=
  m.tests.all fun g =>
    ((b.spine m ++ b.repeats m).all fun e => !g.applies e) &&
    ((g.src == b.probe) || (b.fan m).all (fun e => !g.applies e))

def Method.clean (m : Method) := m.blocks.all (Block.clean m)

structure Compiles (m : Method) (b : Body) : Prop where
  control : m.graph = b.code
  tests : m.tests = b.guards
  table : m.sites = b.sites
  clean : m.clean = true

end
end FormalProof4FHE.HasteBoots.HayateRustMir
