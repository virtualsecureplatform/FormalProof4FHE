module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryBatchReturn

@[expose] public section
/-! Recover the entire batch of point draws and the digit check of the same query vector. -/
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
set_option maxHeartbeats 6600000
set_option maxRecDepth 64000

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
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcRelocate (value push pop)
open Loop.Wiring.Prelude (ReadOnly okValue)
variable {compute : PairMethod} {num width : Nat} {tr pp : Addr} {out : Datum}
open NativeRootMessage (Digest)
open HayateRustRoles (singleGate)
variable {solo : Bool} {fields₀ : HeaderData} {packet : Datum} {digits : List Datum}
    {dims : Dimensions} {test₀ : DigitTest} {ids : Fin 4 → Digest}
    {safe : ReadOnly machine}
open Parents (Before)
open HayateRustMir (Tick)
open Loop.Wiring.Prelude (Transition)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pin : Nat} {ptr : Addr} {vs₀ : List Datum}
theorem QuerySource.batch
    (source : ActionSource table obj setup w device)
    (ctx : QuerySource (monitored table obj setup w device) (decode table point) input
      total num width compute dims test₀ fields₀ digits)
    (captured : QueryVisit (monitored table obj setup w device) (decode table point)
      input false us) (many : false = singleGate input.api.kind) (fit : total < 2^64) :
    ∃ frames : Fin total → Window,
      Visitor.Sequence (monitored table obj setup w device) (decode table point) input
        .known 1 total us frames ∧
      QueriesAt (monitored table obj setup w device) (decode table point) input false
        num width compute dims test₀ fields₀ digits frames := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,ev,_,_,_,_,_,_,visit,hit,event,prior,route,active,rfl,child⟩ := captured
  obtain ⟨_,_,_,_,cipher,data,methods,stamps⟩ := ctx.origin
  obtain ⟨qs,slot,verified⟩ := cipher.query_read (fun h => by contradiction) many data methods
    visit.1 route
  have valid := hit.valid visit.2.2.2
  obtain ⟨pin,ptr,loaded,args⟩ := query_visitor_entry cipher methods stamps ctx.geometry fit
    visit.1 route.source valid hit.pc event child.2.1.size
  obtain ⟨frames,rows,read,replies,results⟩ := visitor_windows source ctx.methods methods.std.safe
    cipher.init.storage ctx.stable ctx.fits child active args loaded
  obtain ⟨out,trace⟩ := collected_queries ctx.methods methods.std.safe cipher.init.storage ctx.stable
    child loaded rows replies results
  have cell := child_receipt (k := 64) (d := 238) valid hit.pc event (by decide +kernel)
  have same := ctx.methods.batch_copy route.transferred (cell.trans out)
  have eq : Datum.vector qs = queryVector rows := slot.symm.trans same
  rw [←eq] at trace
  exact ⟨_,read,_,⟨_,_,_,_,_,_,_,_,_,_,_,visit,prior,slot⟩,verified,trace⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
