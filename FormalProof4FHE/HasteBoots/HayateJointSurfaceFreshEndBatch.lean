module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndDirect

@[expose] public section
/-! Relate the batch visitor’s actual zero checks and factor tests to the query vector passed to assembly. -/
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
variable {shape : ShapeBuilder} {cells : Fin 1 → TerminalCell}
    {vs₁ : Fin total → List Datum}
theorem ExtractionSource.batch
    (source : ActionSource table obj setup w device)
    (ctx : ExtractionSource (monitored table obj setup w device) (decode table point) input
      num width shape checks gates)
    (captured : ExtractVisit (monitored table obj setup w device) (decode table point) input false us)
    (many : false = singleGate input.api.kind) (fit : total < 2^64)
    (end₀ : ExecutedOutput (monitored table obj setup w device) (decode table point) input false pts) :
    ∃ frames : Fin total → Window,
      Visitor.Sequence (monitored table obj setup w device) (decode table point) input
        .extract 1 total us frames ∧
      ExtractedAt (monitored table obj setup w device) (decode table point) input false
        num width shape checks gates frames pts := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,ev,_,_,_,_,visit,hit,event,active,rfl,child⟩ := captured
  obtain ⟨_,_,_,_,_,_,_,cipher,switch,make,stamps,_,batch⟩ := ctx.origin
  have valid := hit.valid visit.2.2.2
  have prior := hit.prefix_run visit.2.2.2
  obtain ⟨_,formed,inputs⟩ := cipher.extract_inputs stamps ctx.geometry make switch
    (fun h => by contradiction) visit.1 prior
  obtain ⟨⟨nf,terms,rfl⟩,fixed⟩ := ctx.layout _ formed
  obtain ⟨_,path,read⟩ := extract_transfer cipher.init visit hit end₀
  obtain ⟨_,data,submitted⟩ := batch many
  obtain ⟨pin,_,_,loaded,args⟩ := inputs.batch_entry many fit fixed data submitted ctx.stable
    valid hit.pc event child.2.1.size
  obtain ⟨frames,rows,sequence,replies,outcomes⟩ := extraction_windows source ctx.methods
    cipher.init.storage child active args fixed ctx.stable (ctx.returns _ formed) loaded
  have result := ctx.visitor.exported switch.std.safe cipher.init.storage child loaded rows replies
  rw [fixed_query_vector outcomes] at result
  have returned := (child_receipt (k := 65) (d := 431) valid hit.pc event (by decide +kernel)).trans result
  have grid := batch_grid cipher.init.storage path returned read
  exact ⟨frames,sequence,_,rows,formed,grid,outcomes⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
