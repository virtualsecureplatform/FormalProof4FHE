module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLinkChild

@[expose] public section
/-! Tie the multiplicities to a particular successful block zero read, retaining the parent stack. -/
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
def ReadMatrix (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (n : Nat) (m : Vec (Vec Index)) :=
  ∃ fuel depth start mem xs post ans stop a path p ev,
    VisitedFrame machine point input fuel depth 67 start mem xs post ans stop a path ∧
    Occurs path 0 p ∧ p.event = some ev ∧
    machine.foreign 67 0 p.start ev.taken ev.request = some (ev.answer,p.stop) ∧
    (written p.start).closed.length = n ∧
    countArgument ev.taken ev.request.values = some m

theorem CurrentCall.counts (seen : CurrentCall machine point input 67 0 n us)
    (methods₀ : LinkMethods machine) :
    ∃ m, ReadMatrix machine point input n m ∧ us = [.append (utf8 multiplicities) (countEncoding m)] := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p,ev,visit,here,event,sent,now,rfl⟩ := seen
  obtain ⟨_,loaded,published⟩ := methods₀.counts _ _ _ _ _ sent
  obtain ⟨m,read,rfl⟩ := Option.map_eq_some_iff.mp loaded
  rw [now] at published
  exact ⟨m,⟨_,_,_,_,_,_,_,_,_,_,_,_,visit,here,event,sent,now,read⟩,published⟩

theorem LinkTrace.counts (trace : LinkTrace machine point input 67 n es)
    (methods₀ : LinkMethods machine) (order : Follows Caller.multChild.transcript es) :
    ∃ m ts, ReadMatrix machine point input n m ∧ CurrentFrame machine point input 81 n ts ∧
      segmentTokens n es = [.append (utf8 multiplicities) (countEncoding m)] ++ ts := by
  obtain ⟨x,y,z,rfl⟩ := three_fixed (l := 3) order
  have publish := trace.foreign ⟨1,true,x⟩ (by simp) 0
    "helper::transcript::impl::append_message" rfl (by decide) rfl
  have child := trace.child ⟨2,true,y⟩ (by simp) 12 81 rfl rfl
  have ret : issued n z.start z.stop = [] :=
    trace.silent ⟨3,true,z⟩ (by simp) rfl
  obtain ⟨m,read,sent⟩ := publish.counts methods₀
  exact ⟨m,_,read,child,by simp only [segmentTokens,List.flatMap_cons,List.flatMap_nil,sent,ret,
    List.append_nil]⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
