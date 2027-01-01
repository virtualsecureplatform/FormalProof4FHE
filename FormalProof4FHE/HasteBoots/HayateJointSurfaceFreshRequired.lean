module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortCount

@[expose] public section
/-! Locate every mandatory invocation in a concrete execution and retain the private callee. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model Guard Expr)
open HayateRustMir (Method Tick Register SiteRef events Walk)
open HayateRustOperands (Journal Ready evaluate)
open HayateRustAvailable (Timely Timeline Available Needed)
open HayateRustDataFlow (Stable Mode)
open HayateRustSimulation (Permitted accepting)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n fuel depth : Nat} {a c : Call α} {m : Model α}
    {reg : Journal α} {ref : SiteRef} {r : Register} {code : Method}
    {ticks before rest more : StepsOf α S} {g : Guard} {mode : Mode}
    {span : HayateRustRun.Span α S} {es : List Expr}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {pre ps tail : List (Passage S)}
open HayateRustFlow (Follows Event Plan)
open HayateRustRun (Line Across Effects)
open HayateRustCalls (Target)
open HayateRustSimulation (events_append events_test)
variable {D : Type} {mark : D} {ts : List (Tick D)} {pc : Option Nat}
    {es₀ : List (Line α S)} {e : Line α S}
open Erasure (Base State watch written)
open Logged (Router)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop : State α T}
    {point : Decode α (State α T)} {fx : Effects α S} {target : Target}
open HayateRustAccepted (Surface)
open HayateRustFlow (Stage)
variable {plan : HayateRustFlow.Plan} {st : Stage} {name : String}
    {em : Emission α (Base T)} {ts : List (Line α (State α T))}
open Loop.Wiring.Prelude (Radix Other)
open Cells (Services)
open Erasure (Book decorate)
variable {s : Surface} {svc : Services α T} {radix : Radix} {other : Other}
    {initial : Base T} {machine : Imports (State α T)}
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
variable {k l : Nat} {v : Entry}

def Entered (lib : Imports S) (pick : Decode α S) (entry : Input α S) (i : Nat) :=
  ∃ fuel depth x mem xs post ans y a ps,
    VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps

def Required (i l : Nat) := (library i).plan.any fun p => p.must == [l]

theorem required_event (order : Follows plan es₀)
    (needed : (plan.any fun p => p.must == [l]) = true) :
    ∃ e ∈ es₀, e.letter = l ∧ e.passed = true := by
  induction order with
  | nil => contradiction
  | repeatCall _ _ _ ih =>
    obtain ⟨e,mem,eq⟩ := ih needed
    exact ⟨_,List.mem_cons_of_mem _ mem,eq⟩
  | advance _ here _ ih =>
    rw [List.any_cons,Bool.or_eq_true] at needed
    rcases needed with same | later
    · rw [beq_iff_eq.mp same,List.mem_singleton] at here
      exact ⟨_,List.mem_cons_self,here,rfl⟩
    obtain ⟨e,mem,eq⟩ := ih later
    exact ⟨_,List.mem_cons_of_mem _ mem,eq⟩

theorem required_step (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps)
    (need : Required i l) :
    ∃ p ∈ ps, ∃ ref : SiteRef, ref.letter = l ∧
      Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p) := by
  obtain ⟨_,frame,ret,trace⟩ := visit
  obtain ⟨e,seen,letter,yes⟩ := required_event
    (raw_order boundary frame ret trace (markAt pick i a) ⟨a,x,x⟩) need
  obtain ⟨p,member,ref,hit,same,_⟩ := raw_source frame.top trace seen
  rw [yes] at hit
  exact ⟨p,member,ref,same.symm.trans letter,hit⟩

theorem Entered.first (ok : children lib fuel depth (rootId entry.api) entry.start entry.heap
    (Port.arguments entry.api entry.gates) = some (Port.success,entry.stop)) :
    Entered lib pick entry entry.api.id := by
  cases depth with
  | zero => contradiction
  | succ n =>
    obtain ⟨d,post,_,frame,ret⟩ := Port.frame ok
    obtain ⟨ps,trace,_⟩ := frame.trace
    exact ⟨_,_,_,_,_,_,_,_,_,_,.first,frame,ret,trace⟩

theorem Entered.child (seen : Entered lib pick entry i) (boundary : Cells.Boundary lib)
    (need : Required i l) (link : ((library i).sites l).target = .body k) :
    Entered lib pick entry k := by
  obtain ⟨fuel,d,x,mem,xs,post,ans,y,c,ps,visit⟩ := seen
  obtain ⟨p,member,ref,num,hit⟩ := required_step boundary visit need
  obtain ⟨parent,body,ret,run⟩ := visit
  have dest : (site i ref).target = .body k := by
    rw [site,num,(compiled_methods i).table,link]
  obtain ⟨before,after,place⟩ := List.mem_iff_append.mp member
  obtain ⟨ev,depth,out,event,_,_,frame,success⟩ :=
    (Loop.at_tail run place).1.nested body.top dest hit
  obtain ⟨qs,path,_⟩ := frame.trace
  exact ⟨_,_,_,_,_,_,_,_,_,_,
    .child parent body ret run member hit dest event,frame,success,path⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
