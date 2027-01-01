module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWarmInstalled

@[expose] public section
/-! Check pending transcript budgets at every caller stage, including both handoff edges. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustCalls (Call Value Target)
open HayateRustMir (events Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustFlow (Follows Event Plan Stage)
open HayateRustRun (Line Across Effects)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateRustTokens (Token)

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Erasure (Base State watch written)
open Logged (Router)
variable {α T : Type} {i j n k l fuel depth : Nat} {a c : Call α}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop mid : State α T}
    {target : Target} {name : String} {em : Emission α (Base T)}
    {ts es : List (Line α (State α T))} {q : Line α (State α T)}
    {machine : Imports (State α T)} {us vs : List Token}
variable {point : Decode α (State α T)} {input : Input α (State α T)}
    {path : List (Passage (State α T))} {p : Passage (State α T)} {ref : SiteRef}
    {mem post : Heap} {xs : List Datum} {ans : Reply} {ev : Receipt}
open HayateRustSeries (flatten)
open HayateRustCalls (Site Expr)
open HayateLocations (Version)
open NativeTranscript (utf8)
open Wire (Bytes)
open HayateRustGkr (multiplicities expanded childName childContext sourceName)
open WhirProofBytes (Index Vec)
open WhirMultiProof (Raw)
open HayateRustRun (Span)
open HayateRustUllbcCall (Request)
open HayateRustAccepted (Surface)
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
open Parents (Nested)
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open HayateRustUllbcRelocate (push value)
variable {radix : Radix} {other : Other} {b : Bool} {v : Entry}
    {api : Surface} {ys : List Datum} {packet : Datum} {matrix : Vec (Vec Index)}
    {data : Bool → Vec (Vec Index)} {origin middle taken : Heap}
    {r s d len : Nat} {words : LookupTape}
open Caller.Accounting (spent spent_append)
open Caller.Messages (Gap HeaderBlock marks parentTokens marks_append parent_append)
variable {parts : RoleTokens} {ver : Version} {plan : HayateRustFlow.Plan} {label₀ : Bytes}
    {title : String} {tag : Erasure.Note α} {text₀ : Bytes}
    {e : Line α (State α T)} {f : Passage (State α T)} {z : Window}
open HayateRustFlow (Accepts)
variable {idx budget m : Nat} {level : Extent} {st : Erasure.Tape}

def warmBudget (i : Nat) := if [5,6,7].contains i then 2 else 0

/-- Only stages leading to a role entry require a bound. At the end of
rotation the port call clears the tape immediately before the handoff. -/
def warmNote (i : Nat) (plan : HayateRustFlow.Plan) : Option Nat :=
  if plan.isEmpty then none
  else match i with
  | 0 | 1 | 4 => some (if 9 ≤ plan.length then 0 else if 4 ≤ plan.length then 1 else 2)
  | 5 | 6 | 7 => if plan.length = 2 then some 0 else none
  | 2 | 3 | 17 | 18 | 31 | 32 | 33 | 34 => some 0
  | _ => none

def warmPrice (i l : Nat) : Option Nat :=
  if Extent.silent.siteOK i l then some 0
  else if [0,1,4].contains i then
    if l == 4 || l == 9 then some 1
    else if l == 10 then some 0 else none
  else none

def warmEnter (prior : Option Nat) : Target → Bool
  | .foreign _ => true
  | .body k => !indexedFrame k || prior.any (fun n => n ≤ warmBudget k)

def warmLeave (i l : Nat) (prior : Option Nat) : Option Nat → Bool
  | none => true
  | some bound => decide (0 < (childTraffic i l).ports) ||
      prior.any fun n => (warmPrice i l).any fun m => n + m ≤ bound

def warmStep (i : Nat) (prior next : Option Nat) (l : Nat) :=
  warmEnter prior ((library i).sites l).target && warmLeave i l prior next

def warmPlan (i : Nat) : HayateRustFlow.Plan → Bool
  | [] => true
  | p :: ps =>
    let prior := warmNote i (p :: ps)
    p.loop.all (warmStep i prior prior) &&
      p.must.all (warmStep i prior (warmNote i ps)) && warmPlan i ps

def warmSafe (i : Nat) :=
  let plan := (library i).plan
  (warmNote i plan).all (fun b => indexedFrame i && warmBudget i ≤ b) && warmPlan i plan

set_option maxHeartbeats 74000000 in
set_option maxRecDepth 96000 in
theorem warm_table : (List.range count).all warmSafe = true := by decide +kernel


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
