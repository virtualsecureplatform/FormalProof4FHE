module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLinkEmission

@[expose] public section
/-! Decode the borrowed slice of multiplicity vectors at the Rust append_message call. -/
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

def countWord : Datum → Option Index
  | .bits n => if h : n < 2^32 then some ⟨n,h⟩ else none
  | _ => none

def countVector {A : Type} (read : Datum → Option A) (xs : List Datum) : Option (Vec A) := do
  let ys ← xs.mapM read
  if h : ys.length < 2^64 then some ⟨ys,h⟩ else none

def countRow : Datum → Option (Vec Index)
  | .vector row => countVector countWord row
  | _ => none

def countArgument (mem : Heap) : List Datum → Option (Vec (Vec Index))
  | [_,_,arg] => do
    let slice ← borrowOne mem arg
    let cells ← borrowSlice mem slice
    countVector countRow cells
  | _ => none

def countEncoding (m : Vec (Vec Index)) : Bytes :=
  (NativePrefixCodec.vector (NativePrefixCodec.vector WhirProofBytes.index)).encode m

def storedCount (i : Index) := Datum.bits i.val
def storedRow (row : Vec Index) := Datum.vector (row.val.map storedCount)
def storedCounts (m : Vec (Vec Index)) := m.val.map storedRow

theorem count_vector {A : Type} (read : Datum → Option A) (put : A → Datum)
    (good : ∀ a, read (put a) = some a) (v : Vec A) :
    countVector read (v.val.map put) = some v := by
  have run (xs : List A) : (xs.map put).mapM read = some xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.mapM_cons,good,ih];rfl
  rw [countVector,run,Option.bind_eq_bind,Option.bind_some,dite_eq_left v.property]

theorem count_row (v : Vec Index) : countRow (storedRow v) = some v :=
  count_vector countWord storedCount (fun i => by
    rw [storedCount,countWord,dite_eq_left i.isLt]) v

theorem count_argument {arg x y slice : Datum}
    (first : borrowOne mem arg = some slice)
    (second : borrowSlice mem slice = some (storedCounts matrix)) :
    countArgument mem [x,y,arg] = some matrix := by
  rw [countArgument,first,Option.bind_eq_bind,Option.bind_some,second,Option.bind_eq_bind,
    Option.bind_some]
  exact count_vector countRow storedRow count_row matrix

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
