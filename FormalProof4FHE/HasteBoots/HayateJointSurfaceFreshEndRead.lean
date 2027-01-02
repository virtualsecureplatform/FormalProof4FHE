module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndZero

@[expose] public section
/-! Link one extraction callback’s actual zero-reader interval to the accepted factor test and exported query. -/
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
variable {g₀ : TerminalCell} {gates : Fin total → TerminalCell}
    {checks : EndChecks} {nf : Nat} {terms : List Datum} {cfg₀ proof₀ : Addr}
    {endRows rows : List Datum} {sh pts : Datum}
theorem extract_callback_read
    (source : ActionSource table obj setup w device)
    (methods : FactorMethods (monitored table obj setup w device) checks)
    (storage : Storage (monitored table obj setup w device))
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point) input
      fuel depth 79 start mem xs post ans stop a path)
    (args : ExtractCallback pin cfg₀ proof₀ (factorShape num width nf terms) n g₀ (enter 79 mem xs))
    (fixed : value push (factorShape num width nf terms) = factorShape num width nf terms)
    (stable : g₀.Fixed) (now : (written start).closed.length = 1)
    (returns : ZeroDecodes (monitored table obj setup w device) (decode table point) input
      (factorShape num width nf terms) g₀.zero) :
    ∃ z vs, HasReader (monitored table obj setup w device) (decode table point) input 1
      Visitor.extract.track (issued 1 start stop) z ∧ ans.value = queryRowReply vs ∧
      g₀.Outcome (monitored table obj setup w device) (decode table point) input num width
        (factorShape num width nf terms) checks z.body vs := by
  obtain ⟨outer,p,ev,_,_,_,_,eq,seen,hit,event,active,part,child⟩ :=
    Focus.extract.child_receipt_at source visit now
  obtain ⟨_,_,pos⟩ := List.mem_iff_append.mp hit.member
  obtain ⟨valid,tail⟩ := Loop.at_tail visit.2.2.2 pos
  obtain ⟨_,sent⟩ := prepared_at valid hit.pc event
  have ready := args.ready methods (hit.prefix_run visit.2.2.2)
  have actual : ZeroVisit (monitored table obj setup w device) (decode table point) input
      (factorShape num width nf terms) g₀.zero outer.body ev.answer.value :=
    ⟨_,_,_,_,_,_,_,_,_,_,child,active,part,ready.sent stable fixed sent child.2.1.size,rfl⟩
  obtain ⟨rows,ex,ey,ret,back⟩ := returns _ _ actual
  have reply := callback_export storage visit.2.1 visit.2.2.1 valid hit.pc event tail ret
  rw [back] at reply
  have result := (child_receipt (k := 25) (d := 12) valid hit.pc event (by decide +kernel)).trans ret
  have check := ready.locals.checked ready.layout ready.cells.1 ready.apart ready.tx storage methods
    ⟨p,_,_,valid,hit.pc,rfl,rfl⟩ (callback_path storage.clean visit.2.2.1 valid hit.pc tail).2 result
  let inner : Window := ⟨[],outer.body,[]⟩
  have join : outer.body = inner.all := by simp [inner,Window.all]
  refine ⟨outer.inside inner,rows,⟨eq.trans (Window.join join).symm,
    outer,inner,seen,⟨rfl,rfl,actual.tape⟩,join,rfl⟩,reply,ex,ey,?_,check,back⟩
  rw [ret] at actual
  exact actual

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
