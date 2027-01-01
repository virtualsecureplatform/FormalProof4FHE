module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWarmReach

@[expose] public section
/-! The single-gate switch binder issues its entire parent message at its third site. -/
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

def headerMethod (b : Bool) (v : Entry) :=
  match b,v with
  | false,.direct16 => 58
  | _,_ => role b v

def headerPC : Bool → Entry → Nat
  | true, .direct16 => 99
  | true, .batch => 104
  | true, .general17 => 149
  | false, .direct16 => 34
  | false, _ => 107

def HeaderCall (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (b : Bool) (us : List Token) :=
  CurrentCall machine point input (headerMethod b input.api.kind) (headerPC b input.api.kind)
    (sessionIndex b) us

theorem direct_header (path : Accepts (library 58).code es)
    (trace : LinkTrace machine point input 58 n es) :
    CurrentCall machine point input 58 34 n (segmentTokens n es) := by
  obtain ⟨x,_,rfl,tail⟩ := fixed_next (l := 1) (Caller.inputBind.order path)
  obtain ⟨y,_,rfl,more⟩ := fixed_next tail
  obtain ⟨z,_,rfl,final₀⟩ := fixed_next more
  obtain ⟨ret,_,rfl,done⟩ := fixed_next final₀
  cases done
  have one : issued n x.start x.stop = [] := trace.silent ⟨1,true,x⟩ (by simp) rfl
  have two : issued n y.start y.stop = [] := trace.silent ⟨2,true,y⟩ (by simp) rfl
  have last : issued n ret.start ret.stop = [] := trace.silent ⟨4,true,ret⟩ (by simp) rfl
  simp only [segmentTokens,List.flatMap_cons,one,two,last,List.flatMap_nil,List.nil_append,
    List.append_nil]
  exact trace.foreign ⟨3,true,z⟩ (by simp) 34 "helper::transcript::impl::append_message"
    (by change Located 58 3 34; decide +kernel) (by decide) rfl

theorem CurrentFrame.direct_header (source : ActionSource table obj setup w device)
    (frame : CurrentFrame (monitored table obj setup w device) (decode table point)
      input 58 n us) :
    CurrentCall (monitored table obj setup w device) (decode table point) input 58 34 n us := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,visit,now,rfl⟩ := frame
  rw [frame_output source.boundary source.ok source.routing visit n]
  exact Fresh.direct_header (frame_control source.boundary visit) (source.link_trace visit rfl now)


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
