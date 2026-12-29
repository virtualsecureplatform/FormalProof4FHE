module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcResultCall
public import FormalProof4FHE.HasteBoots.HayateRustSource.UllbcNeeds

@[expose] public section
/-!
# Check the propagation of successful results through source statements
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGuards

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
/-- Pack each candidate into a 16-bit field for efficient kernel checks.
    We check the decoded entries directly. No correctness property of the
    generator or of packing is needed to use an entry. -/
def code : ReturnNeed → Nat
  | .any => 0
  | .never => 1
  | .ok d => 4*(d+1)
  | .flow d => 4*(d+1)+1
  | .flag d b => 4*(d+1)+2+b.toNat

def table (i : Nat) :=
  (returnNeeds i).foldl (fun t p => t ||| ((code p.2 &&& 65535) <<< (16*p.1))) 0

def need (i j : Nat) : ReturnNeed :=
  let x := (table i >>> (16*j)) &&& 65535
  if x == 0 then .any else if x == 1 then .never else
    let d := x/4-1
    match x % 4 with
    | 0 => .ok d
    | 1 => .flow d
    | 2 => .flag d false
    | _ => .flag d true
def holds (mem : Heap) : ReturnNeed → Prop
  | .any => True
  | .ok d => success (mem (.localSlot d)) = true
  | .flow d => failed (mem (.localSlot d)) = false
  | .flag d b => mem (.localSlot d) = .bits b.toNat
  | .never => False

/-- The syntax below deliberately stops at a dereference. A pointer in a
    different slot is not sufficient to conclude its target is disjoint. -/
def separate (d : Nat) : Place → Bool
  | .slot k _ => d != k
  | .field p .. => separate d p
  | _ => false

def nonmoving : Operand → Bool
  | .move _ => false
  | _ => true

def safe : Value → Bool
  | .use x _ | .ref _ _ x => nonmoving x
  | .discriminant _ | .aggregate _ [] => true
  | _ => false

def keeps (d : Nat) : Step → Bool
  | .live k | .dead k => d != k
  | .mention _ => true
  | .assign p val => separate d p && safe val

def follow (d : Nat) (st : Step) : Option Nat :=
  if keeps d st then some d else
    match st with
    | .assign p (.use arg _) =>
      if arg.direct = some d ∧ equivalentDecls arg.ty p.ty = none then p.direct else none
    | _ => none
def extracts (d k : Nat) : Step → Bool
  | .assign p (.discriminant q) => p.direct == some k && q.direct == some d
  | _ => false

def reads (d k : Nat) : List Step → Bool
  | [] => false
  | x :: rest =>
    if extracts d k x then rest.all (keeps k) else keeps d x && reads d k rest

def setsError : Step → Bool
  | .assign p (.aggregate (.data _ (some 1)) _) => p.direct == some 0
  | _ => false

def writesError : List Step → Bool
  | [] => false
  | x :: rest => if setsError x then rest.all (keeps 0) else writesError rest

def avoids (d : Nat) : Operand → Bool
  | .move p => separate d p
  | _ => true
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGuards
