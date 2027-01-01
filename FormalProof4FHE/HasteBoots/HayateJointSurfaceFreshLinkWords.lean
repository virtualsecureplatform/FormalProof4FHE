module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLinkCounts

@[expose] public section
/-! Read the flattened multiplicities and terminal source words in Rust field representation. -/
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
open Caller.Messages (mark marks marks_append parentTokens parent_append Gap)
open Caller.Accounting (spent spent_append)
open HayateParentBytes (secondary)
open HayateRustUllbcCall (Request)
open Logged (Script Op)
open Cells (Choice Services)
variable {tags : List Bytes} {u v₀ : Base T} {mode : Logged.Method α T}
    {req : Request} {svc : Services α T} {tagged : Erasure.Note α}
    {radix : Loop.Wiring.Prelude.Radix} {other : Loop.Wiring.Prelude.Other}
    {ver : Version} {label payload : Bytes} {term : Token}
    {code : Script (Reply × T)}
variable {rule : ActionRule} {choice : Choice α T i j mem req}
    {D : Type} {init last : HayateFlow.Cursor} {result : D}
open Erasure (after instrument project)
variable {D₀ : Type} {data : D₀} {flag : Bool}
    {span : HayateRustRun.Span α (State α T)} {mark₀ : D₀}
variable {g : Visitor} {plan : HayateRustFlow.Plan} {stage : Stage}
    {f : Focus} {inner outer part : Window}
    {ps : List (Passage (State α T))}
open HayateRustFlow (Accepts)
variable {level : Extent} {key : String} {rest pre tail : List (Line α (State α T))}
    {cut : Cut α T} {test : Nat → Bool}
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
variable {b : Bool} {v : Entry} {parts : RoleTokens} {sites : RoleSites}
    {total : Nat} {frames : Fin total → Window} {r : GateWindows total}
    {z : Window} {track : Descent i j} {words : LookupTape}
variable {samples : FinalSamples} {suffix : List Token}
variable {cuts : LookupCuts α T}
open HayateRustGkr (multiplicities expanded childName childContext sourceName)
open HayateTypedInput (marker basis)
variable {body : Script D} {next : Logged.Reply → Script D} {ops : List Token}
    {result₀ : D} {control : HayateFlow.Cursor}
open WhirProofBytes (Index Vec)
open HayateRustUllbcHeap renaming Address → Addr
variable {matrix : Vec (Vec Index)} {rows : List Datum} {ptr : Addr}
open WhirMultiProof (Raw)
variable {sourceRows : Vec (Vec Raw)} {flat : Vec Raw} {x₀ y₀ slice : Datum}

def linkWord : Datum → Option Raw
  | .data 5 none [.bits n] => if h : n < 2^64 then some ⟨n,h⟩ else none
  | _ => none

def linkRow : Datum → Option (Vec Raw)
  | .vector row => countVector linkWord row
  | _ => none

def flatArgument (mem : Heap) : List Datum → Option (Vec Raw)
  | [_,_,arg] => do
    let slice ← borrowOne mem arg
    let cells ← borrowSlice mem slice
    countVector linkWord cells
  | _ => none

def sourcesArgument (mem : Heap) : List Datum → Option (Vec (Vec Raw))
  | [_,_,arg] => do
    let .vector cells ← borrowOne mem arg | none
    countVector linkRow cells
  | _ => none

def flatEncoding (v : Vec Raw) : Bytes := (NativePrefixCodec.vector WhirProofBytes.word).encode v

def sourcesEncoding (m : Vec (Vec Raw)) : Bytes :=
  (NativePrefixCodec.vector (NativePrefixCodec.vector WhirProofBytes.word)).encode m

def linkCell (x : Raw) := Datum.data 5 none [.bits x.val]
def linkVector (row : Vec Raw) := Datum.vector (row.val.map linkCell)
def linkMatrix (m : Vec (Vec Raw)) := Datum.vector (m.val.map linkVector)

theorem link_word (x : Raw) : linkWord (linkCell x) = some x := by
  rw [linkCell,linkWord,dite_eq_left x.isLt]

theorem link_row (v : Vec Raw) : linkRow (linkVector v) = some v :=
  count_vector linkWord linkCell link_word v

theorem flat_argument {arg : Datum}
    (first : borrowOne mem arg = some slice)
    (second : borrowSlice mem slice = some (flat.val.map linkCell)) :
    flatArgument mem [x₀,y₀,arg] = some flat := by
  rw [flatArgument,first,Option.bind_eq_bind,Option.bind_some,second,Option.bind_eq_bind,
    Option.bind_some]
  exact count_vector linkWord linkCell link_word flat

theorem sources_argument {arg : Datum}
    (loaded : borrowOne mem arg = some (linkMatrix sourceRows)) :
    sourcesArgument mem [x₀,y₀,arg] = some sourceRows := by
  rw [sourcesArgument,loaded,Option.bind_eq_bind,Option.bind_some]
  exact count_vector linkRow linkVector link_row sourceRows

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
