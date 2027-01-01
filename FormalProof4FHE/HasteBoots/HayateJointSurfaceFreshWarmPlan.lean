module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitInstallContract

@[expose] public section
/-! Certify a single profile digest and a single transcript constructor on every successful branch. -/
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

def idPlan : HayateRustFlow.Plan := [⟨[1,2,4,5],[3,6,7]⟩,⟨[],[8]⟩]

def idStages : HayateRustFlow.Table := fun j =>
  ⟨.any, if j = 0 then 2 else if j = 18 ∨ j = 22 ∨ 26 ≤ j then 1 else 0⟩

theorem id_order (path : Accepts (library 37).code es) :
    Follows idPlan es :=
  HayateRustFlow.accepted (mark := idStages) (by decide +kernel) path

def buildPlan : HayateRustFlow.Plan :=
  [⟨[],[1,3,5,8,9]⟩,⟨[],[2,4,7,10,11]⟩,⟨[],[6]⟩,⟨[],[12]⟩]

def buildStages : HayateRustFlow.Table
  | 0 => ⟨.any,4⟩
  | 8 | 10 => ⟨.never,0⟩
  | 47 | 49 => ⟨.bit 0 true,3⟩
  | 48 | 50 => ⟨.bit 0 true,4⟩
  | 32 => ⟨.any,3⟩
  | 15 | 21 | 28 | 37 | 39 => ⟨.any,1⟩
  | 19 | 24 | 26 | 33 | 35 | 41 | 43 | 45 | 46 => ⟨.any,2⟩
  | _ => ⟨.any,0⟩

theorem build_order (path : Accepts (library 38).code es) :
    Follows buildPlan es :=
  HayateRustFlow.accepted (mark := buildStages) (by decide +kernel) path


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
