module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLinkTrace

@[expose] public section
/-! Read the flattened vector and both classical commands from the active child. -/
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
theorem LinkTrace.opened (trace : LinkTrace machine point input 81 n es)
    (methods₀ : LinkMethods machine) (order : Follows Caller.lookupChild.classicalPlan es) :
    ∃ flat, segmentTokens n es = [.append (utf8 expanded) (flatEncoding flat)] ++ forkOps := by
  obtain ⟨x,y,z,u,rfl⟩ := four_fixed order
  have publish := trace.foreign ⟨1,true,x⟩ (by simp) 0
    "helper::transcript::impl::append_message" rfl (by decide) rfl
  have fork := trace.foreign ⟨3,true,z⟩ (by simp) 5
    "helper::transcript::impl::fork_classical_extension" rfl (by decide) rfl
  have check : issued n y.start y.stop = [] :=
    trace.silent ⟨2,true,y⟩ (by simp) rfl
  have ret : issued n u.start u.stop = [] :=
    trace.silent ⟨7,true,u⟩ (by simp) rfl
  obtain ⟨_,_,_,read,sent⟩ := publish.emitted methods₀.flat
  obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨_,_,called⟩ := fork.emitted methods₀.fork
  refine ⟨v,?_⟩
  simp only [segmentTokens,List.flatMap_cons,List.flatMap_nil,sent,called,check,ret,
    List.nil_append,List.append_nil]

theorem LinkTrace.closed (trace : LinkTrace machine point input 71 n es)
    (methods₀ : LinkMethods machine) (order : Follows Caller.lookupFinish.classicalPlan es) :
    segmentTokens n es = closeOps := by
  obtain ⟨x,y,z,rfl⟩ := three_fixed (l := 5) order
  have check : issued n x.start x.stop = [] :=
    trace.silent ⟨1,true,x⟩ (by simp) rfl
  have finish := trace.foreign ⟨2,true,y⟩ (by simp) 3
    "helper::transcript::impl::finish_classical_child" rfl (by decide) rfl
  have ret : issued n z.start z.stop = [] :=
    trace.silent ⟨5,true,z⟩ (by simp) rfl
  obtain ⟨_,_,called⟩ := finish.emitted methods₀.finish
  simp only [segmentTokens,List.flatMap_cons,List.flatMap_nil,called,check,ret,List.nil_append,
    List.append_nil]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
