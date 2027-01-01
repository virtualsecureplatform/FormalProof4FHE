module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLinkOrder

@[expose] public section
/-! Retain the active session, nested frames and idle calls when splitting a fixed plan. -/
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
structure LinkTrace (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (i n : Nat) (es : List (Line α (State α T))) : Prop where
  silent : ∀ q ∈ es, Extent.silent.siteOK i q.letter = true →
    issued n q.data.start q.data.stop = []
  foreign : ∀ q ∈ es, ∀ (j : Nat) (name : String), Located i q.letter j →
    reference (siteHooks i j) ≠ none → ((library i).sites q.letter).target = .foreign name →
    CurrentCall machine point input i j n (issued n q.data.start q.data.stop)
  child : ∀ q ∈ es, ∀ (j k : Nat), Located i q.letter j →
    ((library i).sites q.letter).target = .body k →
    CurrentFrame machine point input k n (issued n q.data.start q.data.stop)

theorem ActionSource.link_trace (source : ActionSource table obj setup w device)
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point)
      input fuel depth i start mem xs post ans stop a path)
    (quiet : (traffic (.body i)).ports = 0) (now : (written start).closed.length = n) :
    LinkTrace (monitored table obj setup w device) (decode table point)
      input i n (frameEvents (decode table point) i a path) := by
  constructor
  · intro q seen ok
    exact (source.reached visit n q seen).effect (level := .silent) ok .fused 1
  · intro q seen j name loc hook dest
    exact current_foreign visit seen loc hook dest (source.inner_time visit seen quiet now)
  intro q seen j k loc dest
  exact current_child source.boundary visit seen loc dest (source.inner_time visit seen quiet now)

theorem three_fixed (order : Follows [⟨[],[1]⟩,⟨[],[2]⟩,⟨[],[l]⟩] es) :
    ∃ x y z, es = [⟨1,true,x⟩,⟨2,true,y⟩,⟨l,true,z⟩] := by
  obtain ⟨x,_,one,more⟩ := fixed_next order
  obtain ⟨y,_,two,rest⟩ := fixed_next more
  obtain ⟨z,_,three,done⟩ := fixed_next rest
  cases done
  exact ⟨x,y,z,by rw [one,two,three]⟩

theorem four_fixed (order : Follows Caller.lookupChild.classicalPlan es) :
    ∃ x y z u, es = [⟨1,true,x⟩,⟨2,true,y⟩,⟨3,true,z⟩,⟨7,true,u⟩] := by
  obtain ⟨x,_,one,more⟩ := fixed_next (l := 1)
    (plan := Caller.lookupChild.classicalPlan.drop 1) order
  obtain ⟨y,_,two,rest⟩ := fixed_next (l := 2)
    (plan := Caller.lookupChild.classicalPlan.drop 2) more
  obtain ⟨z,_,three,next⟩ := fixed_next (l := 3) (plan := [⟨[],[7]⟩]) rest
  obtain ⟨u,_,four,done⟩ := fixed_next next
  cases done
  exact ⟨x,y,z,u,by rw [one,two,three,four]⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
