module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderFormats

@[expose] public section
/-! Route the header appends through the same installed table as the preamble and lookup calls. -/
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
open Cells (Output Choice)
variable {ad : StatementAdapters} {r₀ : RosterMethods} {reader : PortReader α}
    {checker : PureFn} {svc : LinkServices α T} {x : Base T} {req : Request}
variable {ops : List Token} {test : List Token → Prop}
    {label₁ : Bytes} {payload : Option Bytes} {name₀ : String} {schedule : InitialSchedule}
variable {writer₀ : HeaderWriter} {site₀ : HeaderSite}

def headerAction (h : HeaderSite) (writer₀ : HeaderWriter) (mem : Heap) (req : Request)
    (respond : LinkReply T h.site.1 h.site.2 mem req) :
    ServiceAction α T h.site.1 h.site.2 mem req :=
  writeAction (by cases h <;> rfl) (by cases h <;> decide) (header_label h)
    (writer₀ h mem req.values) respond

def LinkServices.headerSelect (svc : LinkServices α T) (writer₀ : HeaderWriter) :
    ∀ i j, Base T → (m : Heap) → (q : Request) → ServiceAction α T i j m q
  | 5,99,x,m,q => headerAction .direct writer₀ m q (svc.respond 5 99 x m q)
  | 6,104,x,m,q => headerAction .fused writer₀ m q (svc.respond 6 104 x m q)
  | 7,149,x,m,q => headerAction .prefixed writer₀ m q (svc.respond 7 149 x m q)
  | 58,34,x,m,q => headerAction .single writer₀ m q (svc.respond 58 34 x m q)
  | 20,107,x,m,q => headerAction .batched writer₀ m q (svc.respond 20 107 x m q)
  | i,j,x,m,q => svc.base.select i j x m q

def LinkServices.headers (svc : LinkServices α T) (writer₀ : HeaderWriter) :
    LinkServices α T :=
  { svc with base := { svc.base with select := svc.headerSelect writer₀ } }

def LinkServices.prepared (svc : LinkServices α T) (writer₀ : HeaderWriter)
    (schedule : InitialSchedule) (radix : Radix) :=
  (((svc.headers writer₀).warmup schedule).costed radix).rows

set_option maxHeartbeats 16000000 in
theorem header_selected (h : HeaderSite) :
    (linkTable radix other ad r₀ reader checker
      (svc.prepared writer₀ schedule radix)).select h.site.1 h.site.2 x mem req =
    (protectHeader (α := α) (headerAction h writer₀ mem req
      (svc.respond h.site.1 h.site.2 x mem req)).asChoice).method x := by
  have free : freeMethod ad r₀ h.site.1 h.site.2 = true := by cases h <;> rfl
  have unused : sliceServices checker h.site.1 h.site.2 = none := by cases h <;> rfl
  rw [linkTable,scheduledInputs,ordinary_route free unused]
  cases h <;> rfl

theorem LinkServices.header_methods
    (ok : (linkTable radix other ad r₀ reader checker (svc.prepared writer₀ schedule radix)).Handles
      obj setup w device) :
    HeaderMethods (monitored
      (linkTable radix other ad r₀ reader checker (svc.prepared writer₀ schedule radix))
      obj setup w device) writer₀ := by
  intro h
  refine writes_at ok ?_
  intro x m q
  rw [header_selected]
  exact protected_write (post := header_label h) _ _


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
