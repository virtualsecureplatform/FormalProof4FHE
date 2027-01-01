module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWarmConstructor

@[expose] public section
/-! The inner profile hash costs at most one query and cannot introduce either parent header. -/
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

theorem build_warm (path : Accepts (library 38).code es)
    (events : ActionEvents n 38 es)
    (trace : LinkTrace machine point input 38 n es)
    (installed : Constructors machine) : Warm 1 (segmentTokens n es) := by
  obtain ⟨l,r,x,y,z,ret,left,right,rfl⟩ := build_sequence path
  have digest : Warm 1 (issued n x.start x.stop) := by
    apply (events ⟨l,true,x⟩ List.mem_cons_self).profile
    simp only [List.mem_cons,List.not_mem_nil,or_false] at left
    rcases left with rfl | rfl | rfl | rfl | rfl <;> rfl
  have phases := build_constructor (e := ⟨r,true,y⟩) trace installed
    (List.mem_cons_of_mem _ List.mem_cons_self) right
  have bound := events ⟨6,true,z⟩ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have profile : Warm 0 (issued n z.start z.stop) :=
    Warm.binding (label₀ := utf8 "classical trusted profile") (by decide +kernel)
      (bound.at_foreign rfl)
  have last : issued n ret.start ret.stop = [] :=
    trace.silent ⟨12,true,ret⟩ (by simp) rfl
  change Warm 1 (issued n x.start x.stop ++ (issued n y.start y.stop ++
    (issued n z.start z.stop ++ (issued n ret.start ret.stop ++ []))))
  rw [last,List.append_nil,List.append_nil]
  exact digest.add (phases.add profile)

theorem CurrentFrame.parent_warm (source : ActionSource table obj setup w device)
    (installed : Constructors (monitored table obj setup w device))
    (frame : CurrentFrame (monitored table obj setup w device) (decode table point)
      input 38 n us) : Warm 1 us := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,visit,now,rfl⟩ := frame
  rw [frame_output source.boundary source.ok source.routing visit n]
  exact build_warm (frame_control source.boundary visit) (source.reached visit n)
    (source.link_trace visit rfl now) installed


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
