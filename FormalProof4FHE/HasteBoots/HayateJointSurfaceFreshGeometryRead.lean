module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLayoutBranch

@[expose] public section
/-! Recover the physical geometry query, all intervening writes and the exact branch at the root borrow. -/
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
open Loop.Wiring.Scratch (unchanged)
variable {zone : Nat → Bool} {dst : Nat} {pcs : List Nat}
variable {num : Option Nat} {t : Passage S}
structure GeometryRead (lib : Imports S) (ps : List (Passage S)) (v : Entry) (lift : Bool)
    (q t : Passage S) (e : Receipt) (num : Option Nat) : Prop where
  collected : Occurs ps (rotationPath v).collect q
  seen : Occurs ps (rotationPath v).query t
  start : q.after = t.mem
  query : ReadMethod lib t e (role true v) (rotationPath v).query (rotationPath v).slot 129 liftQuery
  result : e.answer.value = rowsReply num
  enabled : lift = num.isSome

theorem geometry_read (ad : LayoutMethods lib) (safe : ReadOnly lib)
    (run : Execution (handler lib fuel depth) lib.cleanup (role true v) post y (some 0) base x ps)
    (root : Occurs ps (rootBorrow true v lift).path.borrow r) :
    ∃ q t e num, GeometryRead lib ps v lift q t e num ∧
      Loop.Wiring.Kept (rootBorrow true v lift).region q.after r.mem := by
  have top : role true v < count := by cases v <;> decide
  obtain ⟨p,n,examined,edge,inside,kept⟩ := retained_interval run root (layout_interval v lift)
    top (by cases v <;> cases lift <;> rfl)
    (keep := (rootBorrow true v lift).region)
    (fun _ _ _ h step => layout_kept ad safe step (List.all_eq_true.mp (layout_retains v lift) _ h))
  obtain ⟨t,asked,after,_⟩ := examined.previous (j := (rotationPath v).query) run (rotation_unique v)
    top (by cases v <;> decide) (by cases v <;> rfl)
  obtain ⟨q,collected,before,_⟩ := asked.previous (j := (rotationPath v).collect) run
    (rotation_unique v) top (by cases v <;> decide) (by cases v <;> rfl)
  have reader := ad.rows (role true v) (rotationPath v).query (by cases v <;> rfl)
  obtain ⟨e,read,_⟩ := read_only_call reader (asked.valid run) asked.pc
    (d := (rotationPath v).slot) (fn := 129) (by cases v <;> decide +kernel)
  obtain ⟨_,_,_,_,_,num,value⟩ := lift_observed read.value
  have observed := examined_rows (v := v) (num := num) (examined.valid run) examined.pc
    (by rw [←after,read.stored,value])
  have same := Option.some.inj (edge.symm.trans observed)
  subst n
  refine ⟨q,t,e,num,⟨collected,asked,before,read,value,matched_branch inside⟩,?_⟩
  obtain ⟨_,_,step⟩ := pure_step (asked.move run) reader
    (d := (rotationPath v).slot) (fn := 129) (by cases v <;> decide +kernel)
  have first := step.kept (keep := (rootBorrow true v lift).region)
    (by cases v <;> cases lift <;> rfl) (by cases v <;> cases lift <;> decide +kernel)
  have second := (examined.move run).kept safe (keep := (rootBorrow true v lift).region)
    (by cases v <;> cases lift <;> decide +kernel)
  rw [before]
  rw [after] at first
  exact (first.trans second).trans kept

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
