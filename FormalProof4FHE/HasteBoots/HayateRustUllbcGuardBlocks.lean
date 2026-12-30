module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGuards

@[expose] public section
/-!
# Backward checks for Result plumbing, Boolean guards and the return slot
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGuardBlocks

open HayateRustSource (sourceBody siteHooks releaseLayout count resultImplementation ResultOp)
open HayateRustUllbc (BasicBlock Invocation Target Operand)
open HayateRustUllbcCall (Function Request Reply prepare)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcExit (checked success Dispose)
open HayateRustUllbcDriver (Handler Receipt invoke answer)
open HayateRustUllbcStack (Imports Child handler children)
open HayateRustUllbcResult
open HayateRustUllbcTargets (index)
open HayateRustUllbcInput (Input call)
open HayateRustUllbcProjection (regular)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcResultSites
open HayateRustUllbcStore (write replace root_eq)
open HayateRustUllbcMove (takeAll take)
open HayateRustSource (returnNeeds ReturnNeed equivalentDecls)
open HayateRustUllbc (End Step Value Place)
open HayateRustUllbcRvalue (step assign evaluate ascribe)
open HayateRustUllbcProjection (Hook)
open HayateRustUllbcHeap (Root address operand read)
open HayateRustUllbcExit (leave choose drop readBits)
open HayateRustUllbcDriver (Next block)
open HayateRustUllbcGuards
open HayateRustUllbcProjection (callee)
open HayateRustMir (Instruction Poll SiteRef)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n u : Nat} {bb : BasicBlock} {inv : Invocation}
    {req : Request} {mem after out : Heap} {s t : S} {ev : Option Receipt}
variable {op : ResultOp} {f : Payload} {lib : Imports S} {cleanup : Dispose}
    {fuel depth id : Nat}
variable {p : Place} {v : Datum} {test : Operand} {st : Step} {rhs : Value} {xs : List Step}
    {e : End} {pc : Option Nat} {result : Next S} {h : Handler S}
variable {how : Poll} {ref : SiteRef} {job : Option SiteRef} {b : Bool}
/-- The return slot must survive every possible cleanup successor. -/
def tail (i : Nat) : End → Bool
  | .ret => checked i
  | .jump j => need i j == .ok 0
  | .drop p _ j _ => separate 0 p && need i j == .ok 0
  | .bool test y n => avoids 0 test && need i y == .ok 0 && need i n == .ok 0
  | .switchInt test arms fallback =>
    avoids 0 test && need i fallback == .ok 0 && arms.all fun a => need i a.2 == .ok 0
  | _ => false
def continuing (i j : Nat) (inv : Invocation) (d : Nat) : Bool :=
  match inv.dest.direct, fn inv.func with
  | some slot, some (_,op) =>
    inv.args.head?.bind Operand.direct == some d &&
      match op with
      | .expect .. => true
      | .branch .. => need i j == .flow slot
      | .map .. | .mapErr .. => need i j == .ok slot
      | .residual .. => false
  | _, _ => false

def pass (i d : Nat) (bb : BasicBlock) : Bool :=
  match bb.body.foldlM follow d with
  | none => false
  | some src =>
    match bb.exit with
    | .call inv j _ => continuing i j inv src
    | .jump j => need i j == .ok src
    | _ => false

def signal (i d : Nat) (bb : BasicBlock) : Bool :=
  match bb.exit with
  | .switchInt test arms fallback =>
    match test.direct with
    | some slot => reads d slot bb.body && need i (choose 1 fallback arms) == .never
    | _ => false
  | _ => false

def flag (i d : Nat) (b : Bool) (bb : BasicBlock) : Bool :=
  match bb.exit with
  | .bool test yes no =>
    bb.body.isEmpty && test.direct == some d && need i (if b then no else yes) == .never
  | _ => false
def residual (i j : Nat) (inv : Invocation) : Bool :=
  match fn inv.func with
  | some (_, .residual ..) => inv.dest.direct == some 0 && need i j == .ok 0
  | _ => false

def impossible (i : Nat) (bb : BasicBlock) : Bool :=
  if writesError bb.body then tail i bb.exit else
    match bb.exit with
    | .call inv j _ => need i j == .never || residual i j inv
    | .jump j => need i j == .never
    | .bool _ yes no => need i yes == .never && need i no == .never
    | _ => false

def condition (i : Nat) (bb : BasicBlock) : ReturnNeed → Bool
  | .any => true
  | .ok 0 => bb.body.all (keeps 0) && tail i bb.exit
  | .ok d => pass i d bb
  | .flow d => signal i d bb
  | .flag d b => flag i d b bb
  | .never => impossible i bb

def required (d : Nat) : Poll → ReturnNeed
  | .result => .ok d
  | .expectFalse => .flag d false
  | .expectTrue => .flag d true

def entry (i j : Nat) (inv : Invocation) : Option Instruction → Bool
  | some (.invoke _ d how _) => inv.dest.direct == some d && need i j == required d how
  | some (.unwrap src) =>
    match fn inv.func with
    | some (_, .expect _) => (inv.args.head?.bind Operand.direct) == some src
    | _ => false
  | _ => true

def first (i : Nat) (bb : BasicBlock) (inv : Invocation) :=
  ((callee releaseLayout (siteHooks i bb.number) inv).interpret (inv.dest.base.getD 0))[0]?

def check (i : Nat) (bb : BasicBlock) :=
  condition i bb (need i bb.number) &&
    match bb.exit with
    | .call inv j _ => entry i j inv (first i bb inv)
    | _ => true
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGuardBlocks
