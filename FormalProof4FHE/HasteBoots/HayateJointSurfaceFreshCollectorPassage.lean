module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCollectorMemory

@[expose] public section
/-! Recover the read-only collector call for a specified passage, including the exact batch extraction. -/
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
variable {rosters : RosterMethods} {site : BatchSite} {base : Heap}
theorem direct_collector (ad : PureCollectors lib rosters)
    (run : Execution (handler lib fuel depth) lib.cleanup (directMethod b) post y (some 0) base x ps)
    (seen : Occurs ps (directPc b) p) :
    ∃ e, ReadMethod lib p e (directMethod b) (directPc b) (directSlot b) 135 rosters.single ∧
      Loop.Wiring.Kept inputSlots e.taken p.after := by
  obtain ⟨e,read,_⟩ := read_only_call (ad.single b) (seen.valid run) seen.pc
    (d := directSlot b) (fn := 135) (by cases b <;> decide +kernel)
  exact ⟨e,read,read.retains seen run (ad.single b) (by cases b <;> decide +kernel)
    (by cases b <;> decide +kernel)⟩

set_option maxHeartbeats 120000000 in
theorem batch_collector (ad : PureCollectors lib rosters)
    (run : Execution (handler lib fuel depth) lib.cleanup site.path.method post y (some 0) base x ps)
    (endSeen : Occurs ps site.path.extract q) :
    ∃ p e, Occurs ps site.path.collect p ∧
      ReadMethod lib p e site.path.method site.path.collect site.path.slot 195 rosters.batch ∧
      Loop.Wiring.Kept inputSlots e.taken p.after ∧
      ∃ w m, site.Stages lib base p.mem p.after w m q.mem q.after := by
  have top : site.path.method < count := by cases site <;> decide
  have cert : uniqueFrom site.path.method site.prior = true := by cases site <;> decide +kernel
  obtain ⟨m,p₄,hm,_⟩ := endSeen.previous (j := site.path.inspect) run cert top
    (by cases site <;> decide) (by cases site <;> rfl)
  obtain ⟨w,p₃,hw,_⟩ := p₄.previous (j := site.path.branch) run cert top
    (by cases site <;> decide) (by cases site <;> rfl)
  obtain ⟨v,p₂,hv,_⟩ := p₃.previous (j := site.path.adjust) run cert top
    (by cases site <;> decide) (by cases site <;> rfl)
  obtain ⟨p,p₁,hp,_⟩ := p₂.previous (j := site.path.collect) run cert top
    (by cases site <;> decide) (by cases site <;> rfl)
  obtain ⟨e,read,_⟩ := read_only_call (ad.batch site) (p₁.valid run) p₁.pc
    (d := site.path.slot) (fn := 195) (by cases site <;> decide +kernel)
  have saved := read.retains p₁ run (ad.batch site) (by cases site <;> decide +kernel)
    (keep := inputSlots) (by cases site <;> decide +kernel)
  refine ⟨p,e,p₁,read,saved,w.mem,m.mem,?_,p₁.move run,?_,?_,?_,endSeen.move run⟩
  · obtain ⟨pre,tail,eq⟩ := List.mem_iff_append.mp p₁.member
    exact ⟨_,_,_,_,_,_,_,run,pre,p,tail,eq,p₁.pc,rfl,rfl⟩
  · rw [hp,←hv]
    exact p₂.move run
  · rw [←hw]
    exact p₃.move run
  · rw [←hm]
    exact p₄.move run

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
