module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVisitorEvents

@[expose] public section
/-! Recover each successful callback from the actual parent journal, with its index and captured loan. -/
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
theorem note_passed (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps)
    (member : p ∈ ps)
    (hit : Tick.call ref flag (markAt pick i a p) ∈ p.notes i (markAt pick i a p)) : flag = true := by
  have path := raw_order boundary visit.2.1 visit.2.2.1 visit.2.2.2 (markAt pick i a) ⟨a,x,x⟩
  obtain ⟨pre,remainder,parts⟩ := List.mem_iff_append.mp member
  have seen : (⟨ref.letter,flag,markAt pick i a p⟩ : Event _) ∈
      events (journal i (markAt pick i a) ps) := by
    rw [parts,journal,List.flatMap_append,List.flatMap_cons,events_append,events_append]
    exact List.mem_append_right _ (List.mem_append_left _ (event_in_journal hit))
  exact path.passed _ seen

def Visitor.Callback (lib : Imports S) (pick : Decode α S) (entry : Input α S)
    (g : Visitor) (n transcript : Nat) (tail : List Datum) (span : HayateRustRun.Span α S) :=
  ∃ fuel depth mem xs post ans ps left right,
    VisitedFrame lib pick entry fuel depth g.callback span.start mem xs post ans span.stop
      span.call ps ∧
    xs[0]? = some (allocated g.cell) ∧
    xs[1]? = some (.tuple [.bits n,left,right]) ∧
    mem (.allocation g.cell) = captured g.tag transcript tail ∧ g.cell ≠ transcript

theorem Visitor.callback_frame (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth g.method x mem xs post ans y a ps)
    (member : p ∈ ps) (turn : g.Turn total transcript tail n p) :
    Callback lib pick entry g n transcript tail (markAt pick g.method a p) := by
  obtain ⟨parent,frame,ret,run⟩ := visit
  obtain ⟨before,after,place⟩ := List.mem_iff_append.mp member
  have valid := (Loop.at_tail run place).1
  obtain ⟨ev,event,ops,kept,flag,hit⟩ := reported valid turn.site (markAt pick g.method a p)
  have link : (site g.method referenceAt).target = .body g.callback := by cases g <;> rfl
  rw [note_passed boundary ⟨parent,frame,ret,run⟩ member hit] at hit
  obtain ⟨r,d,out,found,_,_,child,passed⟩ := valid.nested frame.top link hit
  have same := Option.some.inj (found.symm.trans event)
  subst r
  obtain ⟨path,body,_⟩ := child.trace
  obtain ⟨left,right,index⟩ := index_arg ops turn.index
  exact ⟨_,_,_,_,_,_,path,left,right,
    ⟨.child parent frame ret run member hit link event,child,passed,body⟩,
    receiver ops turn.ready.ref,index,(kept.allocations _).trans turn.ready.fields,turn.ready.diff⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
