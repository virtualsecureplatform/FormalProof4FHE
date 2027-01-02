module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryCapture

@[expose] public section
/-! Prove that the direct verifier digit check consumed the exact point returned by its own transcript sampler. -/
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
structure QuerySource (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (k num width : Nat) (compute : PairMethod) (dims : Dimensions)
    (test₀ : DigitTest) (fields₀ : HeaderData) (digits : List Datum) : Prop where
  start : Started input
  origin : ∃ packet radix other ids,
    CipherSource machine point input packet k fields₀ ∧
    InHeaderPacket packet (digitAddr input.api) (.vector digits) ∧
    SwitchChecks machine dims test₀ radix other ∧
    StampOrigin machine input ids
  geometry : ProfileWords input.heap (.root (.allocation 0)) (keyWords num width)
  fits : num < 2^64
  methods : QueryMethods machine compute
  stable : FixedPairs compute

/-- The query cell is read at a specific passage in a successful switch invocation.
    Retain the execution path so other reads can be matched against the same frame. -/
def ExecutedQuery (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (solo : Bool) (points : Datum) :=
  ∃ fuel depth start mem xs post ans stop a path p,
    VisitedFrame machine point input fuel depth (endpointMethod solo) start mem xs post ans stop a path ∧
    Occurs path (prepareDigitPC solo) p ∧ p.mem (.localSlot (queryLocal solo)) = points

def QueriesAt (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (solo : Bool) (num width : Nat) (compute : PairMethod)
    (dims : Dimensions) (test₀ : DigitTest) (fields₀ : HeaderData) (digits : List Datum)
    (frames : Fin total → Window) :=
  ∃ qs, ExecutedQuery machine point input solo (.vector qs) ∧
    InputVerified dims test₀ solo fields₀ qs digits ∧
    SampledInputs solo compute num width frames (.vector qs)

theorem QuerySource.direct
    (source : ActionSource table obj setup w device)
    (ctx : QuerySource (monitored table obj setup w device) (decode table point) input
      1 num width compute dims test₀ fields₀ digits)
    (captured : QueryVisit (monitored table obj setup w device) (decode table point)
      input true us) (one : true = singleGate input.api.kind) :
    ∃ z, HasReader (monitored table obj setup w device) (decode table point)
        input 1 inputTrack us z ∧
      QueriesAt (monitored table obj setup w device) (decode table point) input true
        num width compute dims test₀ fields₀ digits (total := 1) (fun _ => z) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,ev,_,_,_,_,_,_,visit,hit,event,prior,route,active,rfl,child⟩ := captured
  obtain ⟨_,_,_,_,cipher,data,methods,stamps⟩ := ctx.origin
  obtain ⟨qs,slot,verified⟩ := cipher.query_read (fun _ => rfl) one data methods visit.1 route
  have valid := hit.valid visit.2.2.2
  obtain ⟨_,sent⟩ := prepared_at valid hit.pc event
  have key := (cipher.init.frame (solo := true) visit.1 (fun _ => rfl)).1
  have params := stamps.switch_fields (solo := true) ctx.geometry visit.1
  obtain ⟨tr,pp,args⟩ := direct_query_args cipher.init.storage key.transcript params route.source
    sent child.2.1.size
  obtain ⟨z,read,draw⟩ := known_draw source ctx.methods.known methods.std.safe child active args ctx.fits
  obtain ⟨vs,out,trace⟩ := draw.result ctx.stable
  have cell := child_receipt (k := 59) (d := 120) valid hit.pc event (by decide +kernel)
  have same := ctx.methods.direct_copy route.transferred (cell.trans out)
  have eq : qs = vs := Datum.vector.inj (slot.symm.trans same)
  subst qs
  refine ⟨z,read,_,⟨_,_,_,_,_,_,_,_,_,_,_,visit,prior,slot⟩,verified,?_⟩
  intro i
  exact ⟨_,trace,by exact ⟨Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt),rfl⟩⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
