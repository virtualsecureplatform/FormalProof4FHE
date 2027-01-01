module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLinkRead

@[expose] public section
/-! Derive all GKR child boundaries from the installed operations and the submitted row read. -/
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
variable {x y z last : Span α (State α T)} {words : LookupTape} {m : Vec (Vec Index)}
theorem CurrentFrame.opened (source : ActionSource table obj setup w device)
    (methods₀ : LinkMethods (monitored table obj setup w device))
    (frame : CurrentFrame (monitored table obj setup w device) (decode table point) input 67 n us) :
    ∃ m flat, ReadMatrix (monitored table obj setup w device) (decode table point) input n m ∧
      us = Caller.Messages.enter (countEncoding m) (flatEncoding flat) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,visit,now,rfl⟩ := frame
  rw [frame_output source.boundary source.ok source.routing visit n]
  obtain ⟨m,ts,read,child,sent⟩ := (source.link_trace visit rfl now).counts methods₀
    (Caller.multChild.order (frame_control source.boundary visit))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,sub,atChild,rfl⟩ := child
  obtain ⟨flat,called⟩ := (source.link_trace sub rfl atChild).opened methods₀
    (methods₀.fork_order source.boundary sub)
  refine ⟨m,flat,read,?_⟩
  rw [sent,frame_output source.boundary source.ok source.routing sub n,called,fork_enter]

theorem CurrentFrame.closed (source : ActionSource table obj setup w device)
    (methods₀ : LinkMethods (monitored table obj setup w device))
    (frame : CurrentFrame (monitored table obj setup w device) (decode table point) input 71 n us) :
    us = closeOps := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,visit,now,rfl⟩ := frame
  rw [frame_output source.boundary source.ok source.routing visit n]
  exact (source.link_trace visit rfl now).closed methods₀
    (methods₀.close_order source.boundary visit)

theorem CurrentLookup.linked (source : ActionSource table obj setup w device)
    (methods₀ : LinkMethods (monitored table obj setup w device))
    (current : CurrentLookup (monitored table obj setup w device) (decode table point) input n words)
    (quiet : words.Adjacent) :
    ∃ m, ReadMatrix (monitored table obj setup w device) (decode table point) input n m ∧
      words.Linked (countEncoding m) := by
  have calls := current.calls source
  obtain ⟨m,flat,read,published⟩ := calls.child.opened source methods₀
  obtain ⟨_,_,values,_,sent⟩ := calls.terminal.emitted (methods₀.terminal _)
  exact ⟨m,read,⟨_,published⟩,quiet.products,quiet.top,⟨values,sent⟩,quiet.close,
    calls.finish.closed source methods₀⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
