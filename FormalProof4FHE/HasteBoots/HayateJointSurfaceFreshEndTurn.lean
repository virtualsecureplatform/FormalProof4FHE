module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndRead

@[expose] public section
/-! Bind the selected row to the worker's real child frame, transcript and return slot. -/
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
open HayateRustSimulation (events_append)
theorem extract_turn_read
    (source : ActionSource table obj setup w device)
    (methods : FactorMethods (monitored table obj setup w device) checks)
    (storage : Storage (monitored table obj setup w device))
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point) input
      fuel depth 65 start mem xs post ans stop a path)
    (now : (written start).closed.length = 1)
    (args : ExtractionArgs pin cfg₀ proof₀ (factorShape num width nf terms) gates p.mem)
    (fixed : value push (factorShape num width nf terms) = factorShape num width nf terms)
    (gate : Fin total) (stable : (gates gate).Fixed)
    (returns : ZeroDecodes (monitored table obj setup w device) (decode table point) input
      (factorShape num width nf terms) (gates gate).zero)
    (member : p ∈ path)
    (turn : Visitor.extract.Turn total (Visitor.keyCell pin) [] gate.val p) :
    ∃ z vs, HasReader (monitored table obj setup w device) (decode table point) input 1
      Visitor.extract.track (issued 1 p.start p.stop) z ∧
      p.after (.localSlot 15) = queryRowReply vs ∧
      (gates gate).Outcome (monitored table obj setup w device) (decode table point) input num width
        (factorShape num width nf terms) checks z.body vs := by
  let mark := markAt (decode table point) 65 a p
  have seen : Occurs path 4 p := ⟨member,turn.site⟩
  have valid := seen.valid visit.2.2.2
  obtain ⟨ev,event,ops,_,_,hit⟩ := Visitor.reported (g := .extract) valid turn.site mark
  rw [note_passed source.boundary visit member hit] at hit
  have line : (⟨Visitor.referenceAt.letter,true,mark⟩ : Line _ _) ∈
      frameEvents (decode table point) 65 a path := by
    obtain ⟨_,_,eq⟩ := List.mem_iff_append.mp member
    rw [frameEvents,eq,journal,List.flatMap_append,List.flatMap_cons,events_append,events_append]
    exact List.mem_append_right _ (List.mem_append_left _ (event_in_journal hit))
  have active := source.inner_time visit line rfl now
  have link : (site 65 Visitor.referenceAt).target = .body 79 := rfl
  obtain ⟨r,depth',m,found,_,_,child,pass⟩ := valid.nested visit.2.1.top link hit
  have same := Option.some.inj (found.symm.trans event)
  subst r
  obtain ⟨ps,run,_⟩ := child.trace
  have nested : VisitedFrame (monitored table obj setup w device) (decode table point)
      input fuel depth' 79 p.start ev.taken ev.request.values m ev.answer p.stop mark.call ps :=
    ⟨.child visit.1 visit.2.1 visit.2.2.1 visit.2.2.2 member hit link event,child,pass,run⟩
  have held := (visitor_callback (g := .extract) (by intro h; contradiction) storage valid turn.site event turn.ready).2.1
  have callback := args.callback gate ops turn.ready turn.index held fixed stable child.size
  obtain ⟨z,vs,read,ret,trace⟩ := extract_callback_read source methods storage nested callback
    fixed stable active returns
  have result := child_receipt (k := 79) (d := 15) valid turn.site event (by decide +kernel)
  exact ⟨z,vs,read,result.trans ret,trace⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
