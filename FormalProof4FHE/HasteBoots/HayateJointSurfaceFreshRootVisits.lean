module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePortRootChecks

@[expose] public section
/-! Keep the visited frame and the actual passages when following predecessors back from a required call. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n k l dst fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S} {s : Surface}
    {x y : S} {mem post first after : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {v : Entry}
open Parents (Before)
open Loop (Incoming uniqueFrom)
open Loop.Wiring.Prelude (Transition)
variable {back : Incoming}

variable {zone : Nat → Bool} {origin : Heap}

structure Occurs (ps : List (Passage S)) (j : Nat) (p : Passage S) : Prop where
  member : p ∈ ps
  pc : p.number = j

theorem Occurs.valid (seen : Occurs ps j p)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) origin x ps) :
    p.Valid (handler lib fuel depth) lib.cleanup i := by
  obtain ⟨_,_,eq⟩ := List.mem_iff_append.mp seen.member
  exact (Loop.at_tail run eq).1

theorem Occurs.move (seen : Occurs ps j p)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) origin x ps) :
    Transition lib i j p.mem p.after := ⟨_,_,_,seen.valid run,seen.pc,rfl,rfl⟩

theorem Occurs.previous (seen : Occurs ps dst p)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) origin x ps)
    (cert : uniqueFrom i back = true) (top : i < count)
    (nz : dst ≠ 0) (pos : back dst = some j) :
    ∃ q, Occurs ps j q ∧ q.after = p.mem ∧ q.stop = p.start := by
  obtain ⟨init,tail,eq⟩ := List.mem_iff_append.mp seen.member
  obtain ⟨front,q,rfl,ok,step,heap,state⟩ := Loop.previous run eq (by rwa [seen.pc])
  rw [seen.pc] at step
  rw [List.append_assoc] at eq
  exact ⟨q,⟨List.mem_iff_append.mpr ⟨front,p::tail,eq⟩,
    Loop.uniqueFrom_source cert ok top step pos⟩,heap,state⟩

theorem required_visit (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps)
    (need : Required i l) (loc : Located i l j) : ∃ p, Occurs ps j p := by
  obtain ⟨p,member,ref,num,hit⟩ := required_step boundary visit need
  obtain ⟨init,tail,eq⟩ := List.mem_iff_append.mp member
  obtain ⟨_,frame,_,run⟩ := visit
  have valid := (Loop.at_tail run eq).1
  have info := List.all_eq_true.mp loc p.code (List.mem_of_find?_eq_some valid.project)
  have aligned := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  have tag : label i p.number = some ref := marked valid frame.top hit
  refine ⟨p,member,?_⟩
  simpa only [←aligned,tag,Option.map_some,num,bne_self_eq_false,Bool.false_or,
    beq_iff_eq] using info

theorem Occurs.cross (prior : Occurs ps dst p)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) origin x ps)
    (cert : cuts i j zone = true) (top : i < count)
    (start : zone 0 = false) (stop : zone dst = true) :
    ∃ q, Occurs ps j q := by
  obtain ⟨mem,rfl⟩ := prior
  obtain ⟨init,tail,eq⟩ := List.mem_iff_append.mp mem
  clear mem
  induction init using List.reverseRecOn generalizing p tail with
  | nil =>
    subst ps
    have pos := Option.some.inj (Loop.begins run).1
    rw [←pos,start] at stop
    contradiction
  | append_singleton pre q ih =>
    rw [List.append_assoc] at eq
    obtain ⟨valid,more⟩ := Loop.at_tail (pre := pre) run eq
    have next := (Loop.begins more).1
    have num := (MachineCode.number valid.hit).symm.trans valid.aligned.number
    have ok := List.all_eq_true.mp cert q.code (List.mem_of_find?_eq_some valid.project)
    rw [←num,Bool.or_eq_true,beq_iff_eq] at ok
    rcases ok with same | test
    · exact ⟨q,List.mem_iff_append.mpr ⟨pre,p::tail,eq⟩,same⟩
    have move := Loop.outgoing_step valid top (by rw [next];simp)
    rw [next] at move
    have older := List.all_eq_true.mp test _ move
    apply ih (p := q) (tail := p::tail)
    all_goals first | exact eq |
      simpa only [nextPC,Parents.closedEdge,stop,Bool.not_true,Bool.false_or] using older

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
