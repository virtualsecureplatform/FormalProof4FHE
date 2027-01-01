module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDirectLength

@[expose] public section
/-! Recover the prepared arguments and the matching successful child of a required call. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
open Parents (apart reborrow)
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
open Parents (Nested ambient outer_push Foreign Existing walk_kept retain)
open Loop.Wiring.Prelude (Walk Other)
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {origin : Heap} {api : Surface} {ℓ : Nat} {num : Option Nat}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcStore (replace root_eq)
variable {src dst tmp off ty ty' : Nat} {place : Place}
open Loop.Wiring.Prelude (Radix GateSlice)
open Loop (indexAt countWith)
open Parents (Main rotation switching Front)
variable {solo : Bool} {packet : Datum} {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Prelude (mainConfig rotationConfig rotPath prePath rotPrior prePrior
  rotPath_ok prePath_ok rotEntryPCs preEntryPCs rotCfgPCs preCfgPCs rotEntry_ok preEntry_ok
  rotCfg_ok preCfg_ok)
open Loop.Wiring.Prelude (okValue decomp)
open Loop.Wiring (Wired)
variable {u : Nat}
open Loop (signal unequal Word)
open Loop.Wiring (taken)
open HayateRustUllbcEval (vectorLen)
open Loop.Wiring.Prelude (keyConfig switchingConfig)
variable {l : Nat}
theorem visited_child (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps)
    (need : Required i l) (loc : Located i l j)
    (link : ((library i).sites l).target = .body k) :
    ∃ p ev middle d z c qs, Occurs ps j p ∧ p.event = some ev ∧
      PreparedAt i j p.mem middle ev ∧
      VisitedFrame lib pick entry fuel d k p.start ev.taken ev.request.values z ev.answer p.stop c qs := by
  obtain ⟨p,member,ref,num,hit⟩ := required_step boundary visit need
  obtain ⟨parent,body,ret,run⟩ := visit
  have dest : (site i ref).target = .body k := by
    rw [site,num,(compiled_methods i).table,link]
  obtain ⟨before,after,place⟩ := List.mem_iff_append.mp member
  have valid := (Loop.at_tail run place).1
  have info := List.all_eq_true.mp loc p.code (List.mem_of_find?_eq_some valid.project)
  have aligned := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  have tag : label i p.number = some ref := marked valid body.top hit
  have pos : p.number = j := by
    simpa only [←aligned,tag,Option.map_some,num,bne_self_eq_false,Bool.false_or,
      beq_iff_eq] using info
  obtain ⟨ev,d,out,event,_,_,frame,success⟩ := valid.nested body.top dest hit
  obtain ⟨m,sent⟩ := prepared_at valid pos event
  obtain ⟨qs,path,_⟩ := frame.trace
  exact ⟨p,ev,m,d,out,_,qs,⟨member,pos⟩,event,sent,
    .child parent body ret run member hit dest event,frame,success,path⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
