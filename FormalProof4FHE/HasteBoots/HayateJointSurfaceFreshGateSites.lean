module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTapeVisitors

@[expose] public section
/-! Link each visible batch callback traversal to its concrete prepared Rust call. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare resolve)
open HayateRustUllbcMove (takeAll)
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcEffects (base destination follow store_away Path Change effects)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace root_eq)
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 44000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Before mutableAt)
open Loop.Wiring (Kept)
open Loop.Wiring.Prelude (Transition Walk)
open Loop.Wiring.Scratch (locals_kept args_kept allowed writable operation write_kept)
open Loop (overwrite)
variable {S : Type} {i j k l d n fuel depth idx : Nat} {lib : Imports S}
    {x y : S} {mem post after mid src dst current taken : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {bb : BasicBlock} {req : Request}
    {keep : List Nat} {code : End} {loans : List Path} {cs : List Change} {inv : Invocation}
    {loc : Root} {ptr : Addr} {r : Datum}
variable {pc : Option Nat} {event : Option Receipt} {written : Heap} {hold : List Nat}
open Parents (apart readPart)
open Loop (Incoming uniqueFrom)
variable {wkr : Nat} {val : Datum} {off len transcript : Nat}
    {tail : List Datum} {pcs : List Nat} {origin : Heap}
variable {srcPC target : Nat}
variable {g : Visitor} {total : Nat}
open HayateRustUllbcEval (tagOrBits)
open Loop renaming Word → RegisterWord
open HayateRustMir (events Tick SiteRef Callee)
open HayateRustFlow (Follows Event)
open HayateRustSimulation (events_append)
open HayateRustCalls (Call)
variable {D α : Type} {mark : D} {labelOf : Passage S → D}
    {ref : SiteRef} {flag : Bool} {a : Call α}
    {pick : Decode α S} {entry : Input α S}
open Parents (localPointer Prepared)
open Loop.Wiring.Prelude (Methods Radix Other)
open HayateRustVerifiers (role)
variable {packet : Datum} {radix : Radix} {other : Other} {v : HayateRustEntry.Entry}
    {pin : Nat}
variable {q : HayateRustRun.Line α S}

theorem child_at_event (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps)
    (seen : q ∈ events (journal i (markAt pick i a) ps))
    (loc : Located i q.letter j)
    (link : ((library i).sites q.letter).target = .body k) :
    ∃ p ev d z qs, Occurs ps j p ∧ p.event = some ev ∧
      Prepared i j p.mem p.middle ev.taken ev.request.values ∧
      q.data = markAt pick i a p ∧
      VisitedFrame lib pick entry fuel d k p.start ev.taken ev.request.values z ev.answer
        p.stop q.data.call qs := by
  obtain ⟨parent,frame,ret,run⟩ := visit
  have order := raw_order boundary frame ret run (markAt pick i a) ⟨a,x,x⟩
  obtain ⟨p,member,ref,hit,same,data⟩ := raw_source frame.top run seen
  rw [order.passed _ seen] at hit
  rw [same] at loc link
  obtain ⟨_,_,whereAt⟩ := List.mem_iff_append.mp member
  have valid := (Loop.at_tail run whereAt).1
  have here := located_note valid frame.top loc hit
  have target : (site i ref).target = .body k := by
    rw [site,(compiled_methods i).table,link]
  obtain ⟨ev,d,z,event,_,_,child,success⟩ := valid.nested frame.top target hit
  have called := valid.called
  rw [event] at called
  obtain ⟨⟨_,_,last⟩,call⟩ := called.visible
  have args := Parents.prepared valid.hit last valid.localRun call.prepared
  rw [here] at args
  obtain ⟨qs,path,_⟩ := child.trace
  refine ⟨p,ev,d,z,qs,⟨member,here⟩,event,args,data,?_⟩
  rw [data]
  exact ⟨.child parent frame ret run member hit target event,child,success,path⟩

def Visitor.parent : Visitor → Nat
  | .rotation => 6
  | _ => 20

def Visitor.place : Visitor → Nat
  | .rotation => 267
  | .known => 117
  | .extract => 302

def Visitor.letter : Visitor → Nat
  | .rotation => 12
  | .known => 6
  | .extract => 14

set_option maxHeartbeats 24000000 in
theorem Visitor.linked (g : Visitor) :
    Located g.parent g.letter g.place ∧
    ((library g.parent).sites g.letter).target = .body g.method := by
  exact ⟨by cases g <;> decide +kernel,by cases g <;> rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
